"""Rational margins and supplementary quadrature with no floating-point proof steps."""

from decimal import Decimal as D
from decimal import getcontext
from fractions import Fraction as Q
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
b0 = Q(1, 1000)
assert sum(Q(100**i, factorial(i)) for i in range(90)) > 10**40
assert Q(10**12, 10**40) < Q(1, 4 * 10**8)
assert Q(201, 200) * (Q(80, 3) + 4 * b0) + b0**4 * (1 + 8 * b0**2) < Q(2681, 100)
assert Q(201, 200) * Q(56, 3) < 19 and 19 * b0 < Q(1, 10)
assert Q(31, 10) ** 2 / 2 < 5 and 5 * b0 <= Q(1, 10)
assert (35 + Q(201, 200)) * b0 / 10 <= Q(1, 256)
for g in (Q(5, 4), Q(31, 20)):
    for t, d in product([Q(199, 200), Q(201, 200)], repeat=2):
        assert d / 2 - max(0, d - t) == (t - abs(t - d)) / 2
        assert 7 * t / 64 - g / 16 - abs(t - d) / 2 - Q(1, 256) - b0**5 / 10 > t / 400
assert Q(3, 256) - Q(3, 2) * b0**5 / 10 > Q(1, 100)
assert Q(1, 64) - Q(8, 3) * b0 - b0**7 / 10 > Q(1, 100)
assert Q(19, 32) + Q(25, 64) == Q(63, 64)
for j in range(401):
    s = Q(j, 400)
    v = -Q(1, 2) + 3 * s / 8 + ((1 - s / 2) ** 2 + (s / 2) ** 2) / 2
    assert v == (s - Q(1, 4)) ** 2 / 4 - Q(1, 64)
    assert 0 <= s * (1 - s) / 2 <= Q(1, 8)
assert 2 * (2 + Q(1, 16) + Q(1, 8)) - 4 * Q(7, 8) == Q(7, 8)
assert 2 * (2 + Q(1, 8)) - 4 * Q(7, 8) == Q(3, 4)
worst = Q(7, 64) - (Q(31, 320) + Q(1, 200) + Q(1, 256) + b0**5 / 10) / Q(199, 200)
assert worst > Q(306, 100000)
assert 2804 * Q(1, 10**6) <= Q(1, 256)
assert 2**9 - 6 * 2**4 + 15 * 2 - 10 == 436
print("Rational bounds and restart OK. Uniform coefficient in (R) exceeds 0.00306.")

getcontext().prec = 76


def moments(r, theta, mesh):
    # Normalized Gaussian trapezoidal rule on [-14,14]. Both integrands are even.
    total = first = moment = D(0)
    scale = (2 * r).sqrt()
    for i in range(14 * mesh + 1):
        z = D(i) / mesh
        weight = (-z * z / 2).exp() * (1 if i in (0, 14 * mesh) else 2)
        e = (z * scale).exp()
        val = ((e + 1 / e) / 2).ln()
        first += weight * val
        moment += weight * (theta * val).exp()
        total += weight
    return r - first / total, (moment / total).ln() / theta


for b in (D("1e-6"), D("1e-5"), D("1e-4"), D("1e-3")):
    theta = b**3 / 10
    for j in range(1, 17):
        r = b * j / 8
        g, m = moments(r, theta, 8)
        g0, m0 = moments(r, theta, 4)
        assert max(abs(g - g0), abs(m - m0)) < D("1e-35")
        assert 0 < r * r - 8 * r**3 / 3 <= g <= r * r
        assert r - g <= m <= r - r * r + 8 * r**3 / 3 + 2 * theta * r
print("64 one-sign and fractional-moment checks OK on two Gaussian meshes.")
