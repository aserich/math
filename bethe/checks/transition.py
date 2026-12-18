"""Section 7.4. Rational checks for q=3 and the bimodal degree law."""
from fractions import Fraction as F


def log_bounds(x, terms=32):
    """Rational bounds for ln(x) from the odd series for 2 atanh((x-1)/(x+1))."""
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x, terms)
        return -hi, -lo
    z = (x - 1) / (x + 1)
    total = 2 * sum(z**(2*k + 1) / (2*k + 1) for k in range(terms))
    tail = 2 * z**(2*terms+1) / ((2*terms + 1) * (1 - z*z))
    return total, total + tail


def regular_and_ising():
    """Additional checks for the two specializations in Section 7.4."""
    # For q=5 and d=4, coexistence has w_c = 2 and ordered rho = 8.
    q, c, w = F(5), F(4), F(2)
    assert w == (q-2)/(2-1) - 1 < q/2
    values = []
    for z in (F(1), F(2)):
        rho = z**3
        assert (1+w)*rho + c == z*(rho+c+w)
        A = (rho+c)**2 + w*(rho**2+c)
        site = ((1+w)*rho+c)**4 + c*(rho+c+w)**4
        values.append(A**2 / (rho*z+c)**3)
        assert values[-1] == site / A**2
    assert values[0] == values[1] == q * (1+w/q)**2

    # Ising: the edge transmits m -> tanh(J) m with tanh(J) = w/(2+w).
    for w in (F(0), F(1, 5), F(2), F(7)):
        for rho in (F(1), F(3, 2), F(5)):
            ratio = ((1+w)*rho + 1) / (rho+1+w)
            assert (ratio-1)/(ratio+1) == w/(2+w) * (rho-1)/(rho+1)


def main():
    regular_and_ising()
    q = F(3)
    c = q - 1
    law = {4: F(15, 16), 5: F(1, 16)}
    assert sum(law.values()) == 1
    dbar = sum(d*p for d, p in law.items())
    nu = sum(d*(d-1)*p for d, p in law.items()) / dbar
    assert (dbar, nu) == (F(65, 16), F(40, 13))

    w, low = F(43, 30), F(33, 25)
    linear = q / (nu - 1)
    assert linear == F(13, 9) and low < w < linear
    assert nu * w / (q + w) == F(1720, 1729) < 1
    # At low, nu * (a-1)/(a+1) < 1, checked without a square root.
    assert (1 + low) * (c + low) / c < ((nu + 1) / (nu - 1))**2

    # The degree-4 ordered solution provides a trial, not a fixed law for D.
    z = F(3, 2)
    rho = z**3
    assert (1 + w) * rho + c == z * (rho + c + w)
    # Direct edge table from W_w and unnormalized inputs (rho,c).
    pp, pm, mm = (1 + w) * rho**2, rho * c, (1 + w / c) * c**2
    A = pp + 2 * pm + mm
    assert A == (rho + c)**2 + w * (rho**2 + c)
    x = (pp + pm) / A
    assert x == rho * z / (rho * z + c) == F(81, 113)
    # Ratio exp(Phi_w(rho) - Phi_w(1)) for the 4-regular tree.
    regular = (A**2 / (rho * z + c)**3) / (q * (1 + w/q)**2)
    assert regular == F(5547, 5537)

    # Mixed trial excess as a rational linear combination of three logarithms.
    ratio = dbar / 4
    terms = ((ratio, regular), ((ratio-1)*x, q*x),
             ((ratio-1)*(1-x), q*(1-x)/c))
    lo = hi = F(0)
    for coeff, arg in terms:
        assert coeff > 0
        # Check the ten-term bound given in the paper as well.
        assert abs((arg - 1)/(arg + 1)) < F(1, 2)
        ten_lo, ten_hi = log_bounds(arg, 10)
        assert ten_hi - ten_lo < F(1, 10**7)
        left, right = log_bounds(arg)
        assert ten_lo <= left <= right <= ten_hi
        lo += coeff * left
        hi += coeff * right
    assert F(661, 100000) < lo <= hi < F(662, 100000)
    assert hi - lo < F(1, 10**24)

    # Independent evaluation of the same trial via the original site/edge
    # functional. Exponentiating clears all rational entropy coefficients.
    power = 64 * x.denominator
    def raised(a, coeff):
        e = coeff * power
        assert e.denominator == 1
        return a**int(e)

    # The four values W(s,t)/pi(s,t) factor as A divided by the
    # two corresponding cavity weights. This cancels the joint entropy
    # and leaves -2*x*log(rho) - 2*s(x) + log(A) before normalization.
    assert pp / A + (pm / A) == x
    assert (pp * mm) / (pm * pm) == (1+w) * (1+w/c)
    direct = (raised(1 / x, x*(1-dbar)) * raised(c / (1-x), (1-x)*(1-dbar))
              * raised(A / (1 + w/q), dbar/2) * raised(rho, -dbar*x)
              / q**power)
    via_regular = F(1)
    for coeff, arg in terms:
        via_regular *= raised(arg, coeff)
    assert direct == via_regular
    print(f"Transition    trial excess {float(lo):.12f}, "
          f"{low} <= w_c < {w} < w_lin = {linear}")


if __name__ == "__main__":
    main()
