"""Independent finite-channel check of the update derivative in Section 6.

Use bit degrees 1, 2 and a single degree-3 check. The local BSC
reliabilities are 0.4 and 0.7. Enumerate complete sign experiments to
evaluate J, then differentiate the degree-at-most-four polynomial in s.
Compare with the infinite series evaluated by the entropy identity.
Numerical diagnostic only. This check is independent of the Lean project.
"""
from collections import defaultdict
from decimal import Decimal as D, getcontext
from itertools import product
from math import prod

getcontext().prec = 76
ONE = D(1)
LN2 = D(2).ln()
CHANNELS = (D("0.4"), D("0.7"))


def combine(*terms):
    out = defaultdict(D)
    for weight, law in terms:
        for x, p in law.items():
            out[x] += weight*p
    return {x: p for x, p in out.items() if p != 0}


def product_law(*laws):
    out = defaultdict(D)
    for draw in product(*(a.items() for a in laws)):
        out[prod(x for x, p in draw)] += prod(p for x, p in draw)
    return dict(out)


def psi(x):
    return x*x.ln()/LN2 if x else D(0)


def parity_gain(*laws):
    # This formula is also multilinear in signed input measures.
    return sum(p*(psi(1+z) + psi(1-z))/2 for z, p in product_law(*laws).items())


def bit(reliability, incoming, degree):
    # Evaluate under independent fair reference signs. Report magnitudes
    # are public. The two likelihoods also give the posterior under the
    # actual observation law, without any message derivatives.
    out = defaultdict(D)
    kl = D(0)
    for draw in product(*([incoming.items()] * degree)):
        weight = prod((p for x, p in draw), start=ONE) / D(2)**(degree+1)
        magnitudes = [reliability] + [x for x, p in draw]
        for signs in product((-1, 1), repeat=degree+1):
            v = prod(1+x*t for x, t in zip(magnitudes, signs))
            w = prod(1-x*t for x, t in zip(magnitudes, signs))
            if v+w:
                kl += weight*psi((v+w)/2)
                out[abs(v-w)/(v+w)] += weight*(v+w)/2
    assert abs(sum(out.values())-1) < D("1e-68")
    return kl, dict(out)


def update(mu):
    messages = product_law(mu, mu)
    return combine(*((D(i+1)/3, bit(c, messages, i)[1])
                     for i, c in enumerate(CHANNELS)))


def objective(mu):
    messages = product_law(mu, mu)
    sites = sum(bit(c, messages, i+1)[0] for i, c in enumerate(CHANNELS))
    return sites - 2*parity_gain(mu, mu, mu)


def check(name, mu):
    nu = update(mu)
    delta = combine((-ONE, mu), (ONE, nu))
    # At most two incoming messages, each sampled using two neighbors.
    # Recover the linear and quadratic coefficients at s=0 from 5 values.
    values = [objective(combine((1-s, mu), (s, nu))) for s in
              (D(i)/4 for i in range(5))]
    c1 = sum(w*y for w, y in zip([-25, 48, -36, 16, -3], values))/3
    c2 = sum(w*y for w, y in zip([35, -104, 114, -56, 11], values))*2/3
    expected = 6*parity_gain(mu, delta, delta)
    assert abs(c1 - expected) < D("1e-63")
    if mu == {D(0): ONE}:
        leading = 3*parity_gain(nu, nu, nu)
        assert abs(c2 - leading) < D("1e-63") and leading > 0
        print(f"{name}   derivative 0   quadratic coefficient {c2:.12f}")
    else:
        assert c1 > 0
        print(f"{name}   derivative {c1:.12f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check("Zero bias", {D(0): ONE})
    check("Magnitude 0.65", {D("0.65"): ONE})
    check("Magnitudes 0.375 and 1, equal mass", {D("0.375"): ONE/2, ONE: ONE/2})
    check("Perfect information", {ONE: ONE})
