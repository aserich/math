"""Local numerical tests for Proposition 14 and 15. No fitted constants enter the proof."""

from itertools import product
from math import exp, expm1, log, log1p


def entropy(p):
    return -p * log(p) - (1 - p) * log1p(-p) if 0 < p < 1 else 0.0


def entropy_drop():
    count = 0
    grid = (0.0, 0.0001, 0.02, 0.35, 0.5, 0.9, 0.9999, 1.0)
    for delta in (0.001, 0.05, 0.2, 0.49):

        def truncated(p):
            r = min(p, 1 - p)
            if r >= delta:
                return entropy(p)
            return r * log((1 - delta) / delta) - log1p(-delta)

        for probability, x, y in product(grid, repeat=3):

            def drop(h):
                return (
                    h(probability * x + (1 - probability) * y)
                    - probability * h(x)
                    - (1 - probability) * h(y)
                )

            smooth = drop(truncated)
            residual = drop(entropy) - smooth
            variance = probability * (1 - probability) * (x - y) ** 2
            assert -1e-13 <= smooth <= variance / (2 * delta * (1 - delta)) + 1e-13
            assert -1e-13 <= residual <= -log1p(-delta) + 1e-13
            count += 1
    return count


def field_drop():
    # Test the midpoint and common-field gains and their combination.
    # The constants here are diagnostic choices on this finite grid.
    count = 0
    for q, w in product((1.01, 1.5, 1.99, 2.0), (1e-7, 0.01, 1.0, 10.0)):
        gamma = 2 if q == 2 else 1
        alpha = gamma / (1 + gamma)

        def z(u):
            return log1p(w * expm1(u) / (exp(u) + q - 1 + w)) / w

        for t, y, u in product(
            (1e-8, 1e-4, 0.05, 1.0),
            (1e-5, 0.001, 0.1, 1.0, 4.0, 100.0),
            (0, 0.001, 0.12, 0.5, 0.99, 1.0),
        ):
            r, speed = u * u, t**alpha
            x = r * y + (1 - r) * t
            mid = z(y / 2) - z(y) / 2
            assert mid >= -1e-15
            gain = z(x) - r * z(y)
            assert gain + 1e-14 >= (1 - r) * max(z(t), 2 * r * mid)
            assert z(x) + 1e-14 >= (u + 1e-6 * speed * (1 - u)) ** 2 * z(y)
            count += 1
    return count


def repair():
    # Exact marginal repair for asymmetric couplings, including zero entries.
    from fractions import Fraction as F
    count = 0
    for q in (2, 3, 4):
        for a, b, c, d in product(range(q), repeat=4):
            r = [[F(0) for _ in range(q)] for _ in range(q)]
            r[a][b] += F(2, 3)
            r[c][d] += F(1, 3)
            rows = list(map(sum, r))
            cols = list(map(sum, zip(*r)))
            for delta in (F(1, 100), F(1, 3)):
                target = cols[:]
                target[b] -= delta
                target[(b + 1) % q] += delta
                den = 1 + q * delta
                new = [[(v + (target[j] - cols[j] + delta) / q) / den
                        for j, v in enumerate(row)] for row in r]
                assert min(map(min, new)) >= 0
                assert list(map(sum, new)) == [(v + delta) / den for v in rows]
                assert list(map(sum, zip(*new))) == [(v + delta) / den for v in target]
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print(f"Refinements  {entropy_drop()} entropy and {field_drop()} field comparisons, {repair()} exact table repairs")
