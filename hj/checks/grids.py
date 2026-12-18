"""Two-level quadrature for the scaled gradient and the off-diagonal bias bound."""

from itertools import product
from math import exp, fsum, log, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Symmetric two-by-two matrices use order 11, 12, 22. In the bias test
# these are the two coordinates i and 3 of the full path.
mesh = [j * 0.8 for j in range(-10, 11)]
weights = [exp(-x * x / 2) for x in mesh]
normal = [(x, w / fsum(weights)) for x, w in zip(mesh, weights)]


def fields(delta, spins):
    a, c, d = delta
    h = sqrt(2 * a)
    j = 2 * c / h
    k = sqrt(2 * d - j * j)
    for (x, p), (y, r) in product(normal, repeat=2):
        yield p * r, [exp(h * x * s + (j * x + k * y) * t) for s, t in spins]


def evaluate(path, spins, masses, gradient=False):
    a, b = path[:3], path[3:]
    prior = [
        p * exp(-b[0] * x * x - 2 * b[1] * x * y - b[2] * y * y)
        for (x, y), p in zip(spins, masses)
    ]
    inner = list(fields([v - u for u, v in zip(a, b)], spins))
    psi = 0
    P = [0.0] * 6
    for w1, e1 in fields(a, spins):
        start = [p * u for p, u in zip(prior, e1)]
        total = sx = sy = xx = xy = yy = 0
        for w2, e2 in inner:
            v = [u * t for u, t in zip(start, e2)]
            z = sum(v)
            wt = w2 * sqrt(z)
            total += wt
            if gradient:
                x, y = (sum(r * s[i] for r, s in zip(v, spins)) / z for i in [0, 1])
                sx += wt * x
                sy += wt * y
                xx += wt * x * x
                xy += wt * x * y
                yy += wt * y * y
        psi -= 2 * w1 * log(total)
        if gradient:
            x, y = sx / total, sy / total
            for i, t in enumerate(
                (x * x, x * y, y * y, xx / total, xy / total, yy / total)
            ):
                P[i] += w1 * t
    return (psi, P) if gradient else psi


def test_gradient():
    path = (0.026, 0.009, 0.033, 0.051, 0.003, 0.050)
    law = ([(0.3, 0.7), (-0.7, 0.1), (0.0, -0.45)], [0.15, 0.5, 0.35])
    _, P = evaluate(path, *law, gradient=True)
    a, c, d = [v - u for u, v in zip(P, P[3:])]
    assert a >= 0 and d >= 0 and a * d >= c * c
    residuals = []
    for i, target in enumerate(P):
        eps = 1e-5

        def shifted(t, i=i):
            return evaluate([v + t * (i == j) for j, v in enumerate(path)], *law)

        # K = 2 doubles ordinary derivatives. The off-diagonal varies twice.
        diff = (shifted(eps) - shifted(-eps)) / eps
        residuals.append(abs(diff - target * (2 if i % 3 == 1 else 1)))
    assert max(residuals) < 1e-7
    print(f"Six scaled gradient entries OK, largest residual {max(residuals):.2e}")


def test_bias():
    rng = Random(42)

    def increment(sign):
        a, d = [rng.uniform(0.01, 0.08) for _ in range(2)]
        return a, sign * rng.uniform(0.15, 0.85) * sqrt(a * d), d

    for i in range(12):
        a = increment((-1) ** i)
        b = [x + y for x, y in zip(a, increment((-1) ** (i // 2)))]

        def initial(u, a=a, b=b):
            return evaluate(
                [*a, *b], [(u / sqrt(3), t / sqrt(3)) for t in [-1, 1]], [0.5, 0.5]
            )

        assert initial(1) <= initial(0) + (a[0] + b[0]) / 6 + 1e-10
    print("Off-diagonal bias bound OK on 12 non-diagonal paths")


test_gradient()
test_bias()
