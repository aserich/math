"""Small diagnostics for Sections 8.2 and 9.3. No simulation or external packages."""
from itertools import combinations, product
from math import exp, fsum, log, prod


def compare(x, y, tol=1e-12):
    if abs(x-y) > tol:
        raise AssertionError((x, y))


def components(d):
    # The finite Poisson tree of size s has probability
    # exp(-ds) (ds)^(s-1)/s! (Borel distribution). Sum with weight 1/s.
    probability = exp(-d)
    series = []
    for s in range(1, 2001):
        series.append(probability/s)
        probability *= d*exp(-d)*(1+1/s)**(s-1)
    extinct = 0.
    for _ in range(2000):
        extinct = exp(d*(extinct-1))
    compare(extinct, exp(d*(extinct-1)))
    compare(fsum(series), extinct*(1-d*extinct/2))
    print(f"d={d:g}, component density {fsum(series):.10f}")


def thinning(q, contrast):
    n, low, high = 4, .45, 1.4
    edges = list(combinations(range(n), 2))
    graphs = list(product((0, 1), repeat=len(edges)))
    labels = list(product(range(q), repeat=n))
    w = lambda a, b: 1 + contrast*(q*(a == b)-1)
    phi = lambda z: z*log(z)-z+1
    weights = [w(a,b) for a,b in product(range(q), repeat=2)]
    compare(fsum(weights)/q**2, 1)
    for d in (low, high):
        compare(fsum(phi(d*z)-d*phi(z) for z in weights)/q**2, phi(d))

    def law(d, planted):
        rates = [[(d/n)*(w(s[i], s[j]) if planted else 1)
                  for i, j in edges] for s in labels]
        if not all(0 < p < 1 for row in rates for p in row):
            raise AssertionError("probabilities outside the open interval")
        return [fsum(prod(p if b else 1-p for p, b in zip(row, g))
                     for row in rates)/len(labels) for g in graphs]

    def thin(distribution):
        t = low/high
        return [fsum(prob*t**sum(h)*(1-t)**(sum(g)-sum(h))
                     for prob,g in zip(distribution,graphs)
                     if all(i <= j for i,j in zip(h,g))) for h in graphs]

    def divergence(p, r):
        return fsum(x*log(x/y) for x,y in zip(p,r))

    small = [law(low, flag) for flag in (True, False)]
    large = [law(high, flag) for flag in (True, False)]
    for p,r in zip(small,large):
        compare(fsum(r), 1)
        for x,y in zip(p, thin(r)):
            compare(x,y)
    if not 0 < divergence(*small) < divergence(*large):
        raise AssertionError("example should strictly lose divergence")
    print(f"q={q}, contrast={contrast:g}, all {len(graphs)} thinned graph probabilities agree")


if __name__ == "__main__":
    # Avoid the slow convergence of the series right at criticality.
    for degree in (0., .4, .75, 1.3, 2., 4.):
        components(degree)
    for colors in (2,3,4):
        for lam in (-.6/(colors-1), .4):
            thinning(colors, lam)
