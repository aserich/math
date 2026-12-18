"""Rational bounds for the binary examples in Section 10. Python >= 3.10, stdlib."""
from fractions import Fraction as Q


def exp_negative(a):
    """Raise bounds on exp(-a/16), obtained by alternating sums, to power 16."""
    x = a / 16
    if not 0 <= x < 1:
        raise ValueError(a)
    total = step = Q(1)
    for i in range(1, 23):
        step *= -x / i
        total += step
    lo = total - step
    assert 0 < lo <= total <= 1
    return lo**16, total**16


def rate(y):
    return (4*y + 11*y**10)/3


def bound(label, left, relation, right):
    assert (left < right if relation == "<" else left > right)
    print(label, f"{float(left):.12f}", relation, f"{float(right):.9f}")


eta, u = Q(1, 10**6), Q(1, 2)
theta = 1 - 2*eta
# Noisy parity with exactly one unknown has zero total correlation.
cost = (2*u*u + 1 - (1-u)**11 - 11*u*(1-u)**10)/3
# The displayed lower bound uses the ninth partial sum for exp(-a).
a = theta * rate(1-u)
assert 0 < a < 1 and a == theta*(2 + Q(11,1024))/3
site = term = Q(1)
for j in range(1,10):
    term *= -a / j
    site += term
assert site < exp_negative(a)[0]
bound("Site entropy lower bound", site, ">", Q("0.511582"))
bound("Half-revelation trial", Q("0.511582") - cost, ">", Q("0.013535"))
# -log eta < 6*2.31 and log 2 > .69. Binary entropy in bits is at most
# eta*(1-log eta)/log(2).
assert exp_negative(Q("2.31"))[1] < Q(1, 10)
assert exp_negative(Q(".69"))[0] > Q(1, 2)
bound("Ignorance", eta*(1 + 6*Q("2.31"))/Q(".69"), "<", Q(".000022"))
z = Q(".01")
assert 1 - theta**2 <= Q(".002")**2
bound("Exponent at z=0.01", Q(".998")*rate(1-z), ">", Q("4.62"))
bound("Affinity after one step", exp_negative(Q("4.62"))[1], "<", z)
bound("Greatest fixed law", z*Q(".75")/Q(".69"), "<", Q(".011"))

# Theorem 4, lower bound after retaining the event of two rare reports.
def lower(z):
    assert z >= 0
    return z*z/2 - z**3/6


def upper(z):
    return lower(z) + z**4/12


lam, d, r = Q(1,2), Q(63,16), Q(1,1000)
s = d*r
assert 0 < s < Q(1,2) and d <= 1/lam**2
assert upper(lam) < d*lower(lam**2)
gap = (d*(1-s)*lower(lam**2*(1-2*s)) - upper(lam)
       - 2*r*lam**2/(1-r) - r**2*lam**2/(1-r)**2)
witness = d*r**2*gap/2
assert witness > Q("1.55e-9")
print("Two-community trial lower bound", f"{float(witness):.15f}", ">", "0.00000000155")
