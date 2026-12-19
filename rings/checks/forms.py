"""Exact rational bracketing for RINGS §11. Standard library, Python 3.11+."""
from fractions import Fraction as F
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR

getcontext().prec = 26


def exp_negative(x):
    """Enclose exp(-x) by consecutive alternating Taylor polynomials."""
    assert 0 <= x <= 15
    term = partial = F(1)
    for i in range(1, 126):
        term *= -x / i
        partial += term
    assert term < 0 and partial > 0
    return partial, partial - term


def zeta(s):
    a, A = exp_negative(2*s/3)
    b, B = exp_negative(s)
    return 1-2*A+b, 1-2*a+B


def gap(k,s):
    a, A = exp_negative(2*s/3)
    b, B = exp_negative(s)
    z, Z = zeta(s)
    return 3*a-B-2+s-(k-1)*s*Z/k, 3*A-b-2+s-(k-1)*s*z/k


def bounds(k):
    lo,hi=F(1),F(2*k)
    assert gap(k,lo)[1]<0<gap(k,hi)[0]
    for _ in range(62):
        s=(lo+hi)/2
        g,G=gap(k,s)
        if g>0:
            hi=s
        else:
            assert G<0
            lo=s
    assert gap(k,lo)[1]<0<gap(k,hi)[0]
    t=lo/(k*zeta(hi)[1]**(k-1))
    T=hi/(k*zeta(lo)[0]**(k-1))
    assert t<T and T-t<F(1,10**15)
    if k==3:
        assert F('1.9263298220')<t<T<F('1.9263298221')
    return lo,hi,t,T


def print_bound(z,up):
    getcontext().rounding=ROUND_CEILING if up else ROUND_FLOOR
    return str((Decimal(z.numerator)/z.denominator).quantize(Decimal("0.000000000000001")))


if __name__=="__main__":
    print("k   s_lower           s_upper              t_lower           t_upper              beta_lower        beta_upper")
    for k in range(3,8):
        a,b,t,T=bounds(k)
        print(k," ".join(print_bound(z,j%2==1) for j,z in enumerate((a,b,t,T,k*t,k*T))))
    print("PASS. All endpoints outward rounded from rational enclosures.")
