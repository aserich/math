"""Exact checks for the (3,5) regular ensemble on the binary erasure channel.

The only order comparisons between nonintegers use fractions. The scalar
reduction, maximization and BP-branch argument are in the paper.
"""
from fractions import Fraction as Q
from math import comb


def y(x):
    return 1 - (1 - x)**4


def noise(x):
    return x / y(x)**2


def fixed_value(x):
    # At a positive fixed point epsilon=x/y(x)^2.
    return x*y(x) - Q(3, 5)*(1 - (1-x)**5 - 5*x*(1-x)**4)


def factor(x):
    u = 1 - x
    return 2 - u - 4*u**2 - 7*u**3


def area_primitive(x):
    # y^3 d(x/y^2)/dx = y - 2xy'. Integrate term by term from zero.
    return sum(Q((-1)**(t+1) * comb(4, t) * (1-2*t), t+1) * x**(t+1)
               for t in range(1, 5))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Polynomials of degree at most five agree at six distinct points.
    for i in range(6):
        x = Q(i, 5)
        assert fixed_value(x) == x**2 * factor(x) / 5 == area_primitive(x)
        assert y(x) - 8*x*(1-x)**3 == 1 - (1-x)**3*(1+7*x)

    # factor is strictly increasing on [0,1]. Above 1/2 the derivative
    # numerator 1-(1-x)^3(1+7x) has derivative 4(1-x)^2(7x-1) >= 0.
    z = Q(1, 2)
    assert 1 - (1-z)**3*(1+7*z) == Q(7, 16)
    xl, xr, el, er = map(Q, ("0.538660", "0.538661", "0.590989", "0.590990"))
    assert z < xl < xr < 1 and factor(xl) < 0 < factor(xr)
    assert el < noise(xl) < noise(xr) < er
    assert noise(z) == Q(128, 225) < el
    # The primitive vanishes at the tie by the fixed_value factorization.
    assert area_primitive(Q(1)) == Q(2, 5)
    print("Regular (3,5), binary erasure channel")
    print("  0.538660 < x_* < 0.538661")
    print("  0.590989 < epsilon_* < 0.590990")
    print("  Area above the tie = 2/5")
    print("  At x = 1/2, epsilon = 128/225 < epsilon_*.")


if __name__ == "__main__":
    main()
