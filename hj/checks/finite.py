"""Direct checks of both spin sums and the Gaussian covariances. Python standard library only."""

from collections import defaultdict
from itertools import product
from math import cosh, exp, fsum, log, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

rng = Random(20261218)
# Use moderate parameters for the identities, outside the small-b gap regime.
b, rho = 0.31, 0.37
axes = [(0, 0), (1, 1), (0, 1), (0, 2)]
ternary = list(product((-1, 0, 1), repeat=3))
six = [x for x in ternary if sum(map(abs, x)) == 1]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def lse(values):
    top = max(values)
    return top + log(fsum(exp(v - top) for v in values))


def check_spins(n, grouped):
    # Sums use unscaled scalar coordinates in the grouped case. Dividing the spins
    # by sqrt(3) and multiplying all three overlaps by 3 gives the same formula.
    # Drop one common log-normalizer per site for the six states. In the
    # product example drop the first two and retain the third.
    d = (1, 1 + b * b * grouped, 2 + b * b * (1.5 + grouped), b)
    scales = [sqrt(c / (n * rho ** (1 if i == 3 else 2))) for i, c in enumerate(d)]
    cells = list(product(range(n), repeat=2))
    universe = list(product(ternary if grouped else six, repeat=n))
    coeff, groups, prior = [], defaultdict(list), []
    for k, state in enumerate(universe):
        groups[tuple(s[:2] for s in state)].append(k)
        coeff.append(
            [
                scale * state[a][i] * state[c][j]
                for scale, (i, j) in zip(scales, axes)
                for a, c in cells
            ]
        )
        if grouped:
            prior.append(
                sum(abs(x) for site in state for x in site) * (2 / rho - log(2))
                - n * log(1 + exp(2 / rho))
            )
        else:
            prior.append(
                sum(
                    ((2 + b * b) * abs(i) + 2 * abs(j)) / rho - log(2)
                    for i, j, _ in state
                )
            )

    def cov(x, y):
        u, v, w = (sum(a[i] * c[i] for a, c in zip(x, y)) / n for i in range(3))
        return (
            n
            * (
                (u + v) ** 2
                + b * b * ((1.5 + grouped) * u * v + grouped * v * v)
                + b * rho * u * w
            )
            / rho**2
        )

    for a, x in enumerate(universe):
        for c in range(a + 1):
            assert abs(dot(coeff[a], coeff[c]) - cov(x, universe[c])) < 2e-12
    for _ in range(3):
        g = [rng.gauss(0, 1) for _ in range(4 * n * n)]
        raw = [
            lp + sqrt(2) * dot(vec, g) - cov(x, x)
            for x, vec, lp in zip(universe, coeff, prior)
        ]
        for fixed, ids in groups.items():
            x, y = (sum(abs(s[i]) for s in fixed) / (rho * n) for i in (0, 1))
            z, r = x + y, b * x
            B = z * z + b * b * ((1.5 + grouped) * x * y + grouped * y * y)
            common = sum(
                scales[l] * fixed[a][i] * fixed[c][j] * g[l * n * n + a * n + c]
                for l, (i, j) in enumerate(axes[:3])
                for a, c in cells
            )
            cost = 0
            for c in range(n):
                field = sqrt(2 * b / (n * rho)) * sum(
                    fixed[a][0] * g[3 * n * n + a * n + c] for a in range(n)
                )
                val = log(cosh(field)) - r
                if grouped:
                    cost += log(1 + exp(2 / rho + val)) - log(1 + exp(2 / rho))
                elif fixed[c] == (0, 0):
                    cost += val
            reduced = (
                n * (2 * z + (not grouped) * b * b * x - rho * z * log(2) - B)
                + sqrt(2) * common
                + cost
            )
            assert abs(lse([raw[j] for j in ids]) - reduced) < 2e-12
    print(
        "ternary" if grouped else "axis",
        n,
        len(universe),
        "configurations,",
        len(groups),
        "patterns, covariance and sums OK",
    )


for n in (1, 2, 3):
    check_spins(n, False)
for n in (1, 2):
    check_spins(n, True)
