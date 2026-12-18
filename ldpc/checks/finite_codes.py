"""Finite-code diagnostics for the replica formula. Run with Python 3.10+.

No proof depends on these tests. Integer masks encode rows over F2.
The erasure, rank and moment-recurrence tests use exact rational arithmetic.
Entropies, posterior comparisons and Gaussian quadrature use floats.
"""

from random import Random
from math import exp, log, sqrt, log1p
from itertools import permutations, product
from math import prod, log2, fsum, factorial, comb
from fractions import Fraction as Q
from collections import Counter, defaultdict


def ent(ps):
    return -fsum(p * log2(p) for p in ps if p > 0)


def h(z):
    return ent([(1 - z) / 2, (1 + z) / 2])


def near(u, v):
    assert abs(u - v) < 1e-10, (u, v)


def masks(ds, ks):
    positions = [i for i, d in enumerate(ds) for _ in range(d)]
    assert len(positions) == sum(ks)
    for perm in permutations(range(len(positions))):
        rows = []
        l = 0
        for j in ks:
            if j:
                row = 0
                for e in perm[l : l + j]:
                    row ^= 1 << positions[e]
                rows.append(row)
                l += j
        yield tuple(rows)


def syndrome(rows, x):
    return tuple((r & x).bit_count() % 2 for r in rows)


def joint(rows, rs, public):
    """Enumerate output cells and their posterior masses under the two experiments."""
    d = len(rs)
    words = [x for x in range(1 << d) if public or not any(syndrome(rows, x))]
    mass = defaultdict(list)
    for x in words:
        for y in range(1 << d):
            mass[(y, syndrome(rows, x) if public else ())].append(
                prod(
                    (1 + (-1 if (x ^ y) >> i & 1 else 1) * r) / 2
                    for i, r in enumerate(rs)
                )
                / len(words)
            )
    return fsum(
        sum(ps) * ent([p / sum(ps) for p in ps]) for ps in mass.values() if sum(ps)
    ), ent(map(sum, mass.values()))


def bec(rows, d):
    code = [x for x in range(1 << d) if not any(syndrome(rows, x))]
    previous = Q(0)
    for e in (Q(1, 5), Q(1, 2), Q(3, 4)):
        err = slope = Q()
        for u in range(1 << d):
            w = e ** u.bit_count() * (1 - e) ** (d - u.bit_count())
            allowed = [x for x in code if not x & ~u]
            null = len(allowed).bit_length() - 1
            assert 2**null == len(allowed)
            err += w * sum(any(x >> i & 1 for x in allowed) for i in range(d)) / (2 * d)
            slope += w * null * (u.bit_count() / e - (d - u.bit_count()) / (1 - e)) / d
        assert err == e * slope / 2 and slope >= previous
        previous = slope


tot = distinct = cases = 0
for ds, ks in [
    ((2, 1, 1, 0), (3, 1, 0)),
    ((2, 2), (2, 2)),
    ((2, 2, 2), (2, 2, 2)),
    ((3, 1, 2), (3, 3)),
    ((1, 1, 1), (3,)),
    ((2, 2, 1), (5,)),
    ((2, 1), (1, 1, 1)),
]:
    d = len(ds)
    freq = Counter(masks(ds, ks))
    tot += sum(freq.values())
    distinct += len(freq)
    assert sum(freq.values()) == factorial(sum(ds))
    for rows in freq:
        bec(rows, d)
        for rs in [(0,) * d, (1,) * d, (0.34,) * d, (0, 1, 0.6, 0.77)[:d]]:
            c, _ = joint(rows, rs, False)
            s, hy = joint(rows, rs, True)
            near(c, s)
            near(c, sum(map(h, rs)) - len(rows) + (d + len(rows) - hy))
            cases += 1
    if ds == (2, 2):
        print("§7 constant sequence", freq)
        near(
            sum(p * joint(rows, (0, 0), False)[0] for rows, p in freq.items()) / 48,
            2 / 3,
        )
print(
    "matchings, row arrays, BSC cases, BEC derivative identities",
    tot,
    distinct,
    cases,
    3 * distinct,
)
# Lemma 5. k=2, one type degree two, old active checks (0,1),(2,3) and vacant 4,5.
for syms in product(range(3), repeat=2):
    forced = [4 + s if a == 2 else 2 * s + a for s, a in enumerate(syms)]
    seen = set()
    for perm in permutations(range(6)):
        new = list(perm) + list(perm[4:6])
        for s, p in enumerate(forced):
            new[4 + s] = new[p]
            new[p] = 6 + s
        assert sorted(new) == list(range(8)) and all(
            new[p] == 6 + s for s, p in enumerate(forced)
        )
        seen.add(tuple(new))
    assert len(seen) == factorial(6)
print("insertion representatives and completions", 9, 9 * 720)


def combine(a, b):
    for sign in [1, -1]:
        t = 1 + sign * a * b
        if t:
            yield abs((a + sign * b) / t), t / 2


def update(xs):
    check = [a * b for a in xs for b in xs]
    nu = defaultdict(float)
    nu[0.4] += 1 / 3
    for b in check:
        for z, p in combine(0.7, b):
            nu[z] += p * 2 / 3 / len(check)
    return nu


def triple(xs, ys, zs):
    return fsum(
        (1 - h(a * b * c)) * p * r * s
        for a, p in xs.items()
        for b, r in ys.items()
        for c, s in zs.items()
    )


for xs, expected in [
    ([0], 0.120552036040),
    ([0.65], 0.001264879835),
    ([0.375, 1], 0.070223943702),
    ([1], 0.520751935618),
]:
    nu = update(xs)
    mu = {x: 1 / len(xs) for x in xs}
    diff = {x: nu.get(x, 0) - mu.get(x, 0) for x in set(nu) | set(mu)}
    value = 6 * triple(mu, diff, diff) if xs != [0] else 3 * triple(nu, nu, nu)
    print("§6", xs, "leading", round(value, 12))
    near(value, expected)
samples = [(0,), (-1, 1), (-0.8, 0.3), (-1, 0.6, 0.2), (0.85,)]


def H(xs, j):
    return 1 - fsum(h(prod(z)) for z in product(xs, repeat=j)) / (len(xs) ** j)


for j, xs, ys in product(range(1, 6), samples, samples):
    mix = 1 - fsum(h(prod(z) * y) for z in product(xs, repeat=j - 1) for y in ys) / (
        len(xs) ** (j - 1) * len(ys)
    )
    assert H(ys, j) - j * mix + (j - 1) * H(xs, j) > -1e-11
for xs, j in product(samples, range(1, 5)):
    msgs = [abs(prod(z)) for z in product(xs, repeat=j - 1)]

    def site(l):
        g = f = 0
        for zz in product(msgs, repeat=l):
            ps = [
                prod((1 + s * z) / 2 for s, z in zip(ss, (0.37,) + zz))
                for ss in product((1, -1), repeat=l + 1)
            ]
            avg = [(p + r) / 2 for p, r in zip(ps, ps[::-1])]
            f += (l + 1 - ent(avg)) / len(msgs) ** l
            g += (
                fsum(
                    a * h((p - r) / (2 * a)) for a, p, r in zip(avg, ps, ps[::-1]) if a
                )
                / len(msgs) ** l
            )
        return f, g

    val = [site(l) for l in range(4)]
    # j degree-one bits, one degree-j check. Compare (2) to (6).
    F, G = val[1]
    J = j * F - (j - 1) * H(xs, j)
    correction = (j - 1) * (1 - H(xs, j)) - j * (1 - H(xs, j - 1))
    near(j * G + correction, j * h(0.37) - 1 + J)
    for deg in range(4):
        f, g = val[deg]
        near(f, g - h(0.37) + deg * H(xs, j - 1))
        for t in (0, 0.25, 0.5, 0.75, 1):
            ft = fsum(
                comb(deg, l) * t**l * (1 - t) ** (deg - l) * val[l][0]
                for l in range(deg + 1)
            )
            assert ft <= f + 1e-12
print("125 tangent, 80 site identities and 400 thinning checks passed")
for a, b in product([Q(i, 12) for i in range(13)], repeat=2):
    last = None
    for i in range(1, 11):
        xi = (
            a ** (2 * i)
            + b ** (2 * i)
            - (a * b) ** (2 * i)
            - sum(p * z ** (2 * i) for z, p in combine(a, b))
        )
        if last is not None:
            assert xi / i <= max(a, b) ** 2 * last / (i - 1)
        last = xi


def g(x):
    return 2 - (1 - x) - 4 * (1 - x) ** 2 - 7 * (1 - x) ** 3


def e(x):
    return x / (1 - (1 - x) ** 4) ** 2


lo = Q(1, 2)
hi = Q(1)
assert e(lo) == Q(128, 225)
for i in range(100):
    mid = (lo + hi) / 2
    if g(mid) < 0:
        lo = mid
    else:
        hi = mid
assert Q(538660, 10**6) < lo < hi < Q(538661, 10**6)
assert Q(590989, 10**6) < e(lo) < e(hi) < Q(590990, 10**6)
# y^3 d epsilon/dx = 1 - 8u^3 + 7u^4 where u=1-x
for x in [lo, hi]:
    u = 1 - x
    assert u - 2 * u**4 + Q(7, 5) * u**5 == Q(2, 5) - x * x * g(x) / 5
print(
    "169 BEC pairs. transition",
    float(lo),
    float(e(lo)),
    "area",
    float(u - 2 * u**4 + Q(7, 5) * u**5),
)

# Rank-formula pullback with heterogeneous erasures and isolated variables.
for degrees, checks in [
    ((2, 1, 1, 0), (3, 1)),
    ((3, 3, 3, 3, 3), (5, 5, 5)),
    ((2, 1, 3), (2, 2, 2)),
]:
    d, m, k = len(degrees), len(checks), sum(checks)
    for probs in [[Q(i + 1, d + 1) for i in range(d)], [Q(1)] * d]:
        s = sum(probs) / d
        theta = sum(p * l for p, l in zip(probs, degrees)) / k
        for alpha in [Q(i, 40) for i in range(41)]:
            x = theta * (1 - alpha)
            y = 1 - sum(j * (1 - x) ** (j - 1) for j in checks) / k
            f = (
                sum(p * y**a for a, p in zip(degrees, probs))
                - sum(1 - (1 - x) ** j - j * x * (1 - x) ** (j - 1) for j in checks)
            ) / d
            pgf = sum((1 - theta + theta * alpha) ** j for j in checks) / m
            dp = (
                sum(j * theta * (1 - theta + theta * alpha) ** (j - 1) for j in checks)
                / m
            )
            z = 1 - dp / (theta * k / m)
            phi = sum(p * z**a for a, p in zip(degrees, probs)) / (d * s) - Q(
                m, d
            ) / s * (1 - pgf - (1 - alpha) * dp)
            assert f == s * phi
print("246 exact residual rank transformations")


# Z-channel counterexample. One check equates two bits. Probability of output 00.
def p00(x):
    return Q(1, 2) ** x.bit_count()


def conditional(wordlist):
    weights = [p00(x) for x in wordlist]
    return float(sum(weights) / len(weights)) * ent([p / sum(weights) for p in weights])


even = conditional([0, 3])
odd = conditional([1, 2])
near(even, 5 * h(0.6) / 8)
near(odd, 0.5)
print("Z-channel block entropy, zero syndrome vs public", even, (even + odd) / 2)

# Theorem 11. Use monotone weights that become constant at index 17.
# The entropy chain rule evaluates the entire constant tail without truncation.
rng = Random(471107)


def weighted(a, qs):
    return qs[-1] * h(a) + fsum(
        (q - qs[-1]) * (1 - a ** (2 * i)) / (log(2) * 2 * i * (2 * i - 1))
        for i, q in enumerate(qs, 1)
    )


for case in range(400):
    a, b = (rng.random(), rng.random()) if case >= 4 else divmod(case, 2)
    qs = sorted(rng.random() for _ in range(17))
    actual = fsum(p * weighted(z, qs) for z, p in combine(a, b))
    upper = weighted(a, qs) + weighted(b, qs) - weighted(a * b, qs)
    assert actual <= upper + 1e-12
print("400 monotone-weight comparisons including endpoints passed")


# Section 8.2. Integrate the translated Gaussian numerator and denominator
# on [-88,88] by a composite trapezoid rule (step 1/32).
def w(u):
    return exp(u / 2) * log1p(exp(-u)) / log(2)


grid = [(i / 32, w(i / 32)) for i in range(-2816, 2817)]


def integral(ell, v):
    return fsum(weight * exp(-((u - ell) ** 2) / (4 * v)) for u, weight in grid)


for p, perfect in ((0.04, 0), (0.21, 0.3), (0.5, 0.2), (0.5, 1)):
    # With probability perfect we receive the true bit and the numerator vanishes.
    # Otherwise the observation is a BSC with crossover p.
    llr = log((1 - p) / p)
    limit = (1 - perfect) * 2 * sqrt(p * (1 - p))
    ratios = []
    for v in (10, 100, 1000, 100000):
        top = (1 - p) * exp(-llr / 2) * integral(llr, v) + p * exp(llr / 2) * integral(
            -llr, v
        )
        ratios.append((1 - perfect) * top / integral(0, v))
    assert abs(ratios[-1] - limit) < 1.1e-5
    assert abs(ratios[-1] - limit) <= abs(ratios[0] - limit) + 1e-12
    print("Gaussian ratio", p, perfect, round(ratios[-1], 8), "target", round(limit, 8))
