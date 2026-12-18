"""Reproducible finite tests of Theorem 1, Corollaries 2 and 13, and Propositions 14–15.

All labeled simple graphs through four vertices plus two multigraphs. Integer
and rational tests cover the partition sums, lift inequalities, the insertion
comparison and the Potts split. Scores and BP intervals use floating point,
so these checks are regression tests only. Run without -O.
"""

from math import log, sqrt, prod, exp, log1p
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache


def subsets(s):
    for bits in product([0, 1], repeat=len(s)):
        yield [e for e, b in zip(s, bits) if b]


def partition(q, fields, edges):
    # b^n Z with q=a/b. fields holds exp(B_i), here 1 or 2.
    a, b = q.numerator, q.denominator
    n = len(fields)

    @lru_cache(None)
    def visit(k, blocks):
        if k == len(edges):
            return b ** (n - len(blocks)) * prod(
                b * prod(fields[i] for i in block) + a - b for block in blocks
            )
        i, j, w = edges[k]
        closed = visit(k + 1, blocks)
        if not w:
            return closed
        linked = tuple(
            sorted(i0 for block in blocks if i in block or j in block for i0 in block)
        )
        merged = tuple(
            sorted(
                [block for block in blocks if i not in block and j not in block]
                + [linked]
            )
        )
        return closed + w * visit(k + 1, merged)

    return visit(0, tuple((i,) for i in range(n)))


def H(*ps):
    return -sum(t * log(t) for t in ps if t > 0)


@lru_cache(None)
def edge(c, w, p, r):
    # optimize ++ mass by solving the odds ratio in the feasible interval
    lo, hi = max(p + r - 1, 0), min(p, r)
    for _ in range(60):
        t = (lo + hi) / 2
        if t * (1 - p - r + t) > (1 + w) * (1 + w / c) * (p - t) * (r - t):
            hi = t
        else:
            lo = t
    t = (lo + hi) / 2
    mm = 1 - p - r + t
    return (
        t * log(1 + w)
        + mm * log(1 + w / c)
        + H(t, p - t, r - t, mm)
        - H(p, 1 - p)
        - H(r, 1 - r)
    )


def main():
    assert __debug__
    split_checks()
    steps = 0
    widest = 0
    graphs = lifts = trials = trees = spins = 0
    for n in range(1, 5):
        bases = list(subsets(list(combinations(range(n), 2))))
        if n == 3:
            bases += [
                [(0, 0), (0, 1), (0, 1), (1, 2)],
                [(1, 1), (2, 2), (0, 1), (1, 2), (0, 2)],
            ]
        for base, q, mode in product(bases, [F(3, 2), F(2), F(3)], [0, 1]):
            f = tuple(1 + (i % 2) * mode for i in range(n))
            es = [
                (i, j, 1 if not mode else (1 + i + 2 * j + k) % 3)
                for k, (i, j) in enumerate(base)
            ]
            z = partition(q, f, es)
            graphs += 1
            c = float(q - 1)
            true = log(z) - n * log(q.denominator)
            steps += insertion(q, f, es, z)
            lower, upper = box(c, f, es)
            assert lower <= upper + 1e-10 and upper <= true + 1e-9, (
                q,
                f,
                es,
                true,
                lower,
                upper,
            )
            widest = max(widest, upper - lower)
            radius_checks(n, es, float(q), true, lower)
            if q.denominator == 1:
                direct = sum(
                    prod(f[i] for i in range(n) if x[i] == 0)
                    * prod(1 + w for i, j, w in es if x[i] == x[j])
                    for x in product(range(int(q)), repeat=n)
                )
                assert z == direct
                spins += 1
            grid = [float(1 / q + (1 - 1 / q) * j / 4) for j in range(5)]
            for x in product(grid, repeat=n):
                v = sum(
                    H(p, 1 - p) + (1 - p) * log(c) + p * log(f[i])
                    for i, p in enumerate(x)
                )
                v += sum(edge(c, w, x[i], x[j]) for i, j, w in es)
                assert v <= true + 1e-10
                trials += 1
            for signs in product([0, 1], repeat=len(es)):
                cover = [
                    (i + s * n, j + (s ^ flip) * n, w)
                    for (i, j, w), flip in zip(es, signs)
                    for s in (0, 1)
                ]
                zz = partition(q, f + f, cover)
                assert zz <= z * z and (any(signs) or zz == z * z)
                lifts += 1
            groups = [{i} for i in range(n)]
            for i, j, _ in es:
                a, b = [next(t for t in groups if k in t) for k in (i, j)]
                if a == b:
                    break
                a.update(b)
                groups.remove(b)
            else:
                # Independent binary-spin sum on a forest. Its exact marginals
                # give trial beliefs with Bethe entropy equal to joint entropy.
                mass = {
                    x: prod(f[i] if t else c for i, t in enumerate(x))
                    * prod(
                        (1 + w if x[i] else 1 + w / c) for i, j, w in es if x[i] == x[j]
                    )
                    for x in product([0, 1], repeat=n)
                }
                zz = sum(mass.values())
                assert abs(log(zz) - true) < 1e-10
                ps = [sum(v * x[i] for x, v in mass.items()) / zz for i in range(n)]
                v = sum(
                    H(p, 1 - p) + (1 - p) * log(c) + p * log(f[i])
                    for i, p in enumerate(ps)
                )
                assert min(ps) >= 1 / float(q) - 1e-12
                assert (
                    abs(v + sum(edge(c, w, ps[i], ps[j]) for i, j, w in es) - true)
                    < 1e-10
                )
                assert abs(lower - true) < 1e-10
                trees += 1
    print(
        "graph/parameter cases",
        graphs,
        "exact 2-lifts",
        lifts,
        "trial vectors",
        trials,
        "forests",
        trees,
        "Potts sums",
        spins,
    )

    print(
        f"Finite       {steps} exact field-shift inequalities, widest BP score interval {widest:.2g}"
    )


def box(c, f, es):
    """Enclose the score of every maximizing vector using its nonnegative BP solution.

    Each directed port transmits g(u), between zero and log(1+w).
    Iterate the two extremes. By monotonicity every fixed point stays between
    them, even without uniqueness. For an upper bound, maximize the site score
    separately on each interval and use increasing K at the upper endpoints.
    The lower bound is the trial at the lower endpoints. All scores are
    extensive and unnormalized. This uses the stationarity argument of §3.
    """
    ports = [(s, w) for i, j, w in es for s in (i, j)]

    def update(msg):
        total = list(map(log, f))
        for k, (s, _) in enumerate(ports):
            total[s] += msg[k ^ 1]
        out = []
        for k, (s, w) in enumerate(ports):
            rho = exp(total[s] - msg[k ^ 1])
            out.append(log1p(w * (rho - 1) / (rho + c + w)))
        return out, [1 / (1 + c * exp(-h)) for h in total]

    lo = [0.0] * len(ports)
    hi = [log1p(w) for _, w in ports]
    for _ in range(400):
        lo, x = update(lo)
        hi, y = update(hi)
        assert all(a <= b + 1e-12 for a, b in zip(x, y))
        if max(b - a for a, b in zip(x, y)) < 1e-13:
            break

    def sites(ps):
        return sum(H(p, 1 - p) + (1 - p) * log(c) + p * log(a) for p, a in zip(ps, f))

    def bonds(ps):
        return sum(edge(c, w, ps[i], ps[j]) for i, j, w in es)

    best = [min(b, max(a, v / (v + c))) for a, b, v in zip(x, y, f)]
    return sites(x) + bonds(x), sites(best) + bonds(y)


def radius_checks(n, es, q, true, lower):
    """Test both finite error shapes with a fixed trial coefficient log q.
    This does not infer a universal constant or test asymptotic exponents.
    """

    def bad(r):
        total = 0
        for i in range(n):
            seen = {i}
            for _ in range(min(r, n)):
                seen |= {v for a, b, _ in es if a in seen or b in seen for v in (a, b)}
            m = sum(a in seen and b in seen for a, b, _ in es)
            total += m >= len(seen)
        return total / n

    for r in (1, 2, 4, 16):
        gap = (true - lower) / n
        assert gap <= log(q) * ((log(2 + r) / r) ** 0.25 + bad(2 * r + 6)) + 1e-9
        assert gap <= log(q) * (r ** (-0.25) + bad(2 * r + 6)) + 1e-9
        if q <= 2:
            assert gap <= log(q) * (r ** (-2 if q < 2 else -1.5) + bad(r)) + 1e-9
            assert (
                gap
                <= log(q) * (log(2 + r) / (sqrt(r) if q == 2 else r) + bad(r)) + 1e-9
            )


def insertion(q, f, es, z):
    """Test the unlogged inequality in §5.1 with each possible last edge.

    Parametrize both segments of the matching path and derive p from x,y.
    Compute E[V] by changing the endpoint weight from f_j to 2*f_j.
    The difference of the two unnormalized sums is Z E[V].
    """
    c = q - 1
    a = 1 / q
    count = 0
    for k, (i, j, w) in enumerate(es):
        old = es[:k] + es[k + 1 :]
        base = partition(q, f, old)
        g = list(f)
        g[j] *= 2
        v = F(partition(q, g, old) - base, base)
        assert a <= v <= 1

        def plus(t):
            return 1 + w * t

        def minus(t):
            return 1 + w * (1 - t) / c

        def M(u, v):
            return u * plus(v) + (1 - u) * minus(v)

        for x, y in ((a, a), (a, (a + v) / 2), (a, v), ((1 + a) / 2, v), (F(1), v)):
            p = x * plus(y) / M(x, y)
            assert a <= p <= 1 and (x == a or y == v)
            g = list(f)
            g[i] *= plus(y) / minus(y)
            g[j] *= plus(x) / minus(x)
            assert partition(q, g, old) * minus(x) * minus(y) <= z * M(x, y)
            for u, t in ((a, v), (F(1), a), (v, (1 + a) / 2)):
                assert M(u, t) * M(x, y) - M(u, y) * M(x, t) == w * (q + w) / c * (
                    u - x
                ) * (t - y)
            count += 1
    return count


def split_checks():
    """Check equality before taking logs in the full Potts lift.

    For each color pair verify f p_i p_j/pi = W x_i x_j/binary_cell
    with matching group labels. This gives exactly the weighted log terms
    of the edge functional. The two collapsed site groups have weights 1,c.
    """
    count = 0
    for q, w in product((2, 3, 4), (0, 1, 3)):
        c = q - 1
        for left, right in product((1, 2, 4), repeat=2):
            colors = [left] + [1] * c
            other = [right] + [1] * c
            full = [
                [u * v * (1 + w * (i == j)) for j, v in enumerate(other)]
                for i, u in enumerate(colors)
            ]
            z = sum(map(sum, full))
            rows = [F(sum(r), z) for r in full]
            cols = [F(sum(r), z) for r in zip(*full)]
            x, y = rows[0], cols[0]
            assert rows[1:] == [(1 - x) / c] * c and cols[1:] == [(1 - y) / c] * c
            W = [[1 + w, 1], [1, 1 + F(w, c)]]
            for i, j in product(range(q), repeat=2):
                a, b = int(i > 0), int(j > 0)
                mass = F((left, c)[a] * (right, c)[b] * W[a][b], z)
                ratio = (1 + w * (i == j)) * rows[i] * cols[j] / F(full[i][j], z)
                assert ratio == W[a][b] * (x, 1 - x)[a] * (y, 1 - y)[b] / mass
            count += 1
    print("Potts       ", count, "exact binary/full-color edge splits")


if __name__ == "__main__":
    main()
