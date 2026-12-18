"""Proposition 12. Verify the formal Taylor coefficients, then sample the deficit."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb, factorial
from itertools import product


def coefficient(n, k):
    """Coefficient of a^k u^n in log(1 + a (exp(u) - 1))."""
    # Expand the logarithm, then (exp(u) - 1)^k by the binomial theorem.
    numerator = sum((-1)**(k-j) * comb(k, j) * j**n for j in range(k + 1))
    return F((-1)**(k+1) * numerator, k * factorial(n))


def numerator(n, q, w):
    """Return [u^n] g_w(u) multiplied by (q+w)^n/w, including w=0.

    Substitution of a=(1+w)/(q+w) and a=1/(q+w) gives a polynomial
    of total degree <= n-1. The geometric sum cancels w exactly.
    """
    return sum(coefficient(n, k) * (q + w)**(n-k)
               * sum((1 + w)**j for j in range(k)) for k in range(1, n+1))


def formal_check():
    # Interpolation is exact. Each coordinate has degree at most n-1.
    for q, w in product((F(5, 4), F(3, 2), F(2)), (F(0), F(1), F(7))):
        assert numerator(1, q, w) == 1
        # If g = A*u*(1+b*u+c*u^2+...), then 1-u*g'/g
        # is -b*u+(b^2-2*c)*u^2+...
        b = numerator(2, q, w) / (q + w)
        assert -b * (q + w) == (2 - q) / 2
        if q == 2:
            c = numerator(3, q, w) / (2 + w)**2
            assert b == 0
            assert (b*b - 2*c) * (2 + w)**2 == 2 * (1 + w) / 3


def scaled_deficit(q, w, u):
    """Evaluate g/w and g'/w with their continuous extensions at zero weight."""
    t = (-u).exp()
    den = 1 + (q - 1 + w) * t
    delta = (1 - t) / den
    response = (1 + w * delta).ln() / w if w else delta
    derivative = (q + w) * t / ((1 + w + (q - 1)*t) * den)
    gamma = 2 if q == 2 else 1
    return (1 - u * derivative / response) / min(u**gamma, D(1))


def main():
    formal_check()
    count = 0
    with localcontext() as ctx:
        ctx.prec = 75
        for q, w in product(map(D, ("1.01", "1.5", "1.99", "2")),
                            map(D, ("0", "1e-12", "0.1", "1", "10", "100"))):
            lead = ((2-q) / (2*(q+w)) if q < 2
                    else 2*(1+w) / (3*(2+w)**2))
            ratio = scaled_deficit(q, w, D("1e-12"))
            assert abs(ratio / lead - 1) < D("1e-8")
            for u in map(D, ("1e-12", "1e-6", ".001", ".1", "1", "3", "15", "60")):
                assert scaled_deficit(q, w, u) > 0
                count += 1
    print(f"Taylor        both coefficients exact, {count} positive scaled deficits")


if __name__ == "__main__":
    main()
