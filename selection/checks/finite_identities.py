"""Small independent diagnostics for Selection. Run with Python >= 3.9, stdlib.

The tests use floating point and natural logs. They do not prove any limit,
selection statement or optimality result. No input files or network required.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import exp, factorial, fsum, log, log1p, prod
from random import Random


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def close(x, y, tolerance=2e-12):
    check(abs(x - y) <= tolerance, (x, y, tolerance))


def phi(z):
    return z * log(z) - z + 1 if z else 1.


def entropy(p):
    return -fsum(x * log(x) for x in p if x)


def normalized(p):
    mass = fsum(p)
    return tuple(x / mass for x in p)


def lists(size, cutoff):
    """Enumerate count vectors of total at most cutoff as sorted event lists."""
    for k in range(cutoff + 1):
        yield from combinations_with_replacement(range(size), k)


def finite_graph(n):
    """Ordered pairs with loops, one side channel and a nonuniform prior."""
    pi, t, x = (.7, .3), .002, .001
    W, v = ((0., 1.8), (.4, 1.3)), (1.1, 0.)
    states = list(product(range(2), repeat=n))
    prior = [prod(pi[a] for a in s) for s in states]
    base = [t/n] * (n*n) + [x] * n
    rates = [[t/n * W[a][b] for a in s for b in s] + [x*v[a] for a in s]
             for s in states]
    cutoff = 5
    # If N ~ Pois(m), Pr(N >= k) <= E binom(N,k) = m^k/k!.
    # The bound also applies to the null and to the mixture. Conditional
    # entropy per vertex on the omitted counts is at most log(2) times this.
    M = max(map(fsum, rates + [base]))
    tail = M**(cutoff+1) / factorial(cutoff+1)
    check(tail < 2e-13, tail)

    # Method 1. Multiply single-count probabilities for every cell.
    pmfs = [[[exp(-u)*u**k/factorial(k) for k in range(cutoff+1)]
             for u in row] for row in rates + [base]]
    direct, mass, mutual, marginal, conditional = [], [], [], [], []
    for events in lists(len(base), cutoff):
        counts = [0] * len(base)
        for j in events:
            counts[j] += 1
        *likelihood, null = [prod(cell[k] for cell, k in zip(row, counts))
                             for row in pmfs]
        joint = [p*l for p, l in zip(prior, likelihood)]
        y = fsum(joint)
        if not y:
            continue
        mass.append(y)
        direct.append(y * entropy(normalized(joint)))
        mutual.append(fsum(z*log(l/y) for z, l in zip(joint, likelihood) if z))
        marginal.append(y*log(y/null))
        conditional.append(fsum(z*log(l/null) for z, l in zip(joint, likelihood) if z))

    # Method 2. Condition on the total count and expand in iid marks.
    # Combine the permutations of each ordered list with the same counts.
    total = list(map(fsum, rates))
    marks = [normalized(row) if m else row for row, m in zip(rates, total)]
    series = []
    for k in range(cutoff+1):
        weights = [p*exp(-m)*m**k/factorial(k) for p, m in zip(prior, total)]
        for events in combinations_with_replacement(range(len(base)), k):
            copies = factorial(k) // prod(factorial(i) for i in Counter(events).values())
            joint = [w * prod(row[i] for i in events) for w, row in zip(weights, marks)]
            y = fsum(joint)
            if y:
                series.append(copies * y * entropy(normalized(joint)))

    h = fsum(direct)/n
    close(fsum(mass), 1., tail + 2e-15)
    close(h, fsum(series)/n)
    close(fsum(conditional), fsum(mutual) + fsum(marginal))
    # Conditional divergence is analytic. Repeated indices share a label.
    iid = sum(pi[a]*pi[b]*phi(W[a][b]) for a, b in product(range(2), repeat=2))
    loop = sum(pi[a]*phi(W[a][a]) for a in range(2))
    side = x*sum(p*phi(z) for p, z in zip(pi, v))
    exact = t*iid + side + t*(loop-iid)/n
    close(exact, fsum(p*fsum(u*phi(r/u) for u, r in zip(base, row))
                      for p, row in zip(prior, rates))/n)
    # On a positive conditional likelihood, |log L| <= M + N*C.
    # E[N 1_{N>K}] = m Pr(Pois(m)>=K). The entropy chain rule also
    # omits at most -log(min pi) times the omitted mass per vertex.
    C = max(abs(log(r/u)) for row in rates for u, r in zip(base, row) if r)
    error = (M*tail + C*M**(cutoff+1)/factorial(cutoff))/n
    close(exact, fsum(conditional)/n, error + 2e-15)
    close(h, entropy(pi) - exact + fsum(marginal)/n,
          error - log(min(pi))*tail + 2e-15)
    check(log(2)*tail < 3e-15, tail)
    print(f"Ordered n={n}, N<={cutoff}, entropy/n={h:.12f}, "
          f"omitted entropy/n < 3e-15, loop correction={t*(loop-iid)/n:.3e}")


def site(pi, exposure, cutoff):
    """Reference series for a two-label root. Yield events and joint masses."""
    marks = list(exposure)
    base = list(exposure.values())
    start = [p * exp(-fsum(b*(v[a]-1) for v, b in exposure.items()))
             for a, p in enumerate(pi)]
    for events in lists(len(base), cutoff):
        ref = exp(-fsum(base))*prod(base[j] for j in events)
        ref /= prod(factorial(k) for k in Counter(events).values())
        joint = tuple(ref*s*prod(marks[j][a] for j in events)
                      for a, s in enumerate(start))
        if fsum(joint):
            yield events, ref, joint


def conversion():
    """Section 2.5. Binary reports are represented by their probability of 1."""
    laws = [[(1., .4), (0., .6)], [(.25, .25), (.75, .75)],
            [(.5, 1.)], [(1., 1.)]]
    cases, residual, full = 0, 0., 0
    for k in (2, 3):
        labels = list(product(range(2), repeat=k))
        grid = (0., .5, 2.) if k == 2 else (0., 2.)
        for table in product(grid, repeat=len(labels)):
            for law in laws:
                p = sum(r*w for r, w in law)
                pi = (1-p, p)
                iid = sum(prod(pi[a] for a in c)*phi(v) for c, v in zip(labels, table))
                H = cost = 0.
                D = defaultdict(float)
                for trial in product(law, repeat=k):
                    ps = [(1-r, r) for r, w in trial]
                    weight = prod(w for r, w in trial)
                    u = [v*prod(x[a] for x, a in zip(ps, c)) for c, v in zip(labels, table)]
                    m = fsum(u)
                    H += weight * phi(m)
                    tc = -entropy(normalized(u)) if m else 0.
                    for j in range(k):
                        if m:
                            tc += entropy([fsum(z for c, z in zip(labels, u) if c[j] == a)/m
                                           for a in range(2)])
                        mark = tuple(sum(v*prod(ps[i][b] for i, b in enumerate(c) if i != j)
                                         for c, v in zip(labels, table) if c[j] == a)
                                     for a in range(2))
                        D[mark] += weight
                    cost += weight*m*tc
                slot = sum(b*sum(r*phi(z) for r, z in zip(pi, v)) for v, b in D.items())
                close(fsum(D.values()), k)
                close(cost, iid + (k-1)*H - slot)
                residual = max(residual, abs(cost - iid - (k-1)*H + slot))
                cases += 1

                # Also evaluate both sides of the full off-fixed-point identity
                # on a nonconstant table at each arity with fully revealing input.
                if law != laws[0] or table != (0.,)*(2**k-1) + (2.,):
                    continue
                t = .08
                # Root total mean <= 2kt <= .48. Cutoff 15 gives tail < 4e-19.
                exposure = {v: t*b for v, b in D.items()}
                h = F = mass = 0.
                for _, ref, joint in site(pi, exposure, 15):
                    y = sum(joint)
                    mass += y
                    h += y*entropy(normalized(joint))
                    F += y*log(y/ref)
                close(mass, 1.)
                check(h > .1, h)  # input entropy is zero
                close(h, entropy(pi) - t*slot + F)
                close(h-t*cost, entropy(pi) - t*iid + F - (k-1)*t*H)
                full += 1
    check(full == 2, full)
    print(f"Section 2.5, {cases} TC identities, max error={residual:.3e}, "
          f"{full} off-fixed-point root checks")


def mixed():
    """Independent conditional refinements at two barycenters (Lemma 7)."""
    rng = Random(721)
    worst = 0.
    for _ in range(1000):
        q = rng.choice((2, 3, 4))

        def simplex(n):
            return normalized([rng.randint(1, 9) for _ in range(n)])

        def coupling():
            weights = simplex(rng.randint(2, 4))
            reports = [(simplex(q), w) for w in weights]
            coarse = tuple(sum(p[i]*w for p, w in reports) for i in range(q))
            return coarse, reports

        p, first = coupling()
        w, second = coupling()
        W = [[rng.choice((0., 0., .3, 1., 3.)) for _ in range(q)] for _ in range(q)]

        def rate(a, b):
            return fsum(x*y*z for x, row in zip(a, W) for y, z in zip(b, row))

        r = rate(p, w)
        difference = information = 0.
        for (a, s), (b, t) in product(first, second):
            R, U, V = rate(a, b), rate(a, w), rate(p, b)
            difference += s*t*(phi(R) - phi(U) - phi(V) + phi(r))
            if R:
                information += s*t*R*log(R*r/(U*V))
        close(difference, information)
        check(difference >= -2e-13, difference)
        worst = min(worst, difference)
    print(f"Mixed differences, 1000 conditional refinements, worst negative part={-worst:.3e}")


def update():
    """Refine the prior report into perfect information in both slots."""
    pi, t = (.6, .4), .12
    W = ((.25, 1.8), (.4, 1.3))
    fine, coarse = {}, {}
    for rows in (W, list(zip(*W))):
        for row, p in zip(rows, pi):
            fine[row] = t*p
        coarse[tuple(sum(p*z for p, z in zip(pi, col)) for col in zip(*rows))] = t
    # Forget the binary report but preserve the slot. This preserves the
    # total count, so truncation retains complete fibers of the map.
    # Mean <= 2t*1.8 = .432, so the omitted probability is below 3e-18.
    grouped = defaultdict(lambda: [0., 0.])
    square = mass = 0.
    for events, _, joint in site(pi, fine, 14):
        key = tuple(i//2 for i in events)
        for a in range(2):
            grouped[key][a] += joint[a]
        mass += sum(joint)
        square += sum(joint)*sum(p*p for p in normalized(joint))
    close(mass, 1.)
    for events, _, joint in site(pi, coarse, 14):
        averaged = grouped.pop(events)
        for a in range(2):
            close(joint[a], averaged[a])
            close(normalized(joint)[a], normalized(averaged)[a])
        square -= sum(joint)*sum(p*p for p in normalized(joint))
    check(not grouped and square > 0., square)
    print(f"Update after coarsening, N<=14, quadratic moment gain={square:.8f}")


def graph_bound(q, n, lam):
    """Corollary 3. Enumerate graphs and labels, then permutations at an anchor."""
    edges = list(combinations(range(n), 2))
    states = list(product(range(q), repeat=n))
    u = 1/n  # d = 1
    probs = [[u*(1 + lam*(q*(s[i] == s[j])-1)) for i, j in edges] for s in states]
    # Given the two colors at i,j in each draw, enumerate all permissible
    # matches of color names. This check uses no symmetry of the posterior.
    colors = list(product(range(q), repeat=2))
    perms = list(permutations(range(q)))
    score = {}
    for (a, b), (c, e) in product(colors, repeat=2):
        matches = [p[e] == b for p in perms if p[c] == a]
        score[a, b, c, e] = sum(matches)/len(matches)

    total = null_total = divergence = square = agree = 0.
    prefixes = defaultdict(float)
    for graph in product((0, 1), repeat=len(edges)):
        joint = [prod(p if g else 1-p for p, g in zip(row, graph))/len(states)
                 for row in probs]
        y = fsum(joint)
        null = u**sum(graph)*(1-u)**(len(graph)-sum(graph))
        total += y
        null_total += null
        divergence += y*log(y/null)
        for k in range(len(edges)+1):
            prefixes[graph[:k]] += y
        for i, j in edges:
            pair = defaultdict(float)
            for s, z in zip(states, joint):
                pair[s[i], s[j]] += z/y
            r = q*sum(pair[a, a] for a in range(q)) - 1
            success = fsum(score[a, b, c, e]*pair[a, b]*pair[c, e]
                           for a, b, c, e in score)
            close(success, 1/q + r*r/(q*(q-1)))
            square += y*r*r
            agree += y*success
    close(total, 1.)
    close(null_total, 1.)
    distinct = agree/len(edges)
    close(distinct, 1/q + square/(len(edges)*q*(q-1)))
    # Uniform ordered pair including the anchor itself.
    close((1 + (n-1)*distinct)/n, 1/n + 2*agree/n**2)
    chain = chi = 0.
    for history, mass in prefixes.items():
        if len(history) < len(edges):
            p = prefixes[history + (1,)]/mass
            chain += mass*(p*log(p/u) + (1-p)*log((1-p)/(1-u)))
            chi += mass*(p-u)**2/(u*(1-u))
    close(chain, divergence)
    upper = u*lam**2*square/(1-u)
    check(divergence <= chi + 2e-13 and chi <= upper + 2e-13, (divergence, chi, upper))
    print(f"SBM q={q}, n={n}, lambda={lam:.5f}, KL={divergence:.6g}, "
          f"sum chi^2={chi:.6g}, bound={upper:.6g}, distinct agreement={distinct:.7f}")


def binary(delta):
    """Appendix A. Compare vector and sign likelihoods with nonzero mean."""
    c, u = 1.3, .18
    nu = {-.5: .3, .8: .7}
    xi = {.25: .08}
    eta = {**xi, **{z: u*p for z, p in nu.items()}}
    signs = (1, -1)

    def report(z):
        return tuple((1 + i*z)/2 for i in signs)

    W = [[c + delta*i*j for j in signs] for i in signs]
    pi = tuple(sum(p*report(z)[a] for z, p in nu.items()) for a in range(2))

    def probe(z):
        return tuple(sum(r*b for r, b in zip(row, report(z))) for row in W)

    exposure = {probe(z): mass for z, mass in eta.items()}
    F = psi = total = 0.
    # The reference and conditional total means are below .5.
    # At cutoff 16 the factorial-moment bound on missing mass is < 3e-20.
    for events, ref, joint in site(pi, exposure, 16):
        points = [list(eta)[j] for j in events]
        dm = [p*exp(-sum((c+delta*i*z)*v for z, v in eta.items()))
              * prod(c+delta*i*z for z in points) for i, p in zip(signs, pi)]
        y = sum(joint)
        close((joint[0]-joint[1])/y, (dm[0]-dm[1])/sum(dm))
        close(log(y/ref), log(sum(dm)) + sum(eta.values()))
        F += y*log(y/ref)
        psi += y*log(sum(dm))
        total += y
    close(total, 1.)
    close(F, psi + sum(eta.values()))
    H = pair = 0.
    for (z, p), (w, r) in product(nu.items(), repeat=2):
        H += p*r*phi(sum(a*b for a, b in zip(report(z), probe(w))))
        rate = c + delta*z*w
        pair += p*r*rate*(log(rate)-1)
    close(H, 1 + pair)
    shift = sum(xi.values()) + u/2
    close(F-u*H/2, psi-u*pair/2 + shift)

    # Finite lists. Use one graph success, a loop failure and one site
    # failure. Average candidate likelihoods before taking the logarithm.
    n = 4
    dm, lr = [], []
    for s in product(range(2), repeat=n):
        weight = prod(pi[a] for a in s)
        success = W[s[0]][s[1]]
        failures = [W[s[2]][s[2]], probe(.25)[s[3]]]
        dm.append(weight*success*prod(1-w/n for w in failures))
        lr.append(weight*success*prod((1-w/n)/(1-1/n) for w in failures))
    close(log(sum(dm))-log(sum(lr)), 2*log1p(-1/n))

    # Expected failure shift with all n^2 ordered pair locations incl. loops.
    mean = pi[0]-pi[1]
    for n in (4, 100, 1000000):
        graph_trials = u*n*(n-1)/2
        close(graph_trials/n**3, u*(1-1/n)/(2*n))
        avg = c + delta*(1/n + (1-1/n)*mean**2)
        failures = graph_trials*(1-avg/n)
        failures += n*n*sum(b*(1-(c+delta*mean*z)/n) for z, b in xi.items())
        correction = failures*log1p(-1/n)/n
        close(correction, -shift, 1/n)
    print(f"Binary delta={delta}, J-P={shift:.6f}, failure shift at n={n} is {correction:.8f}")


if __name__ == "__main__":
    for size in (2, 3, 4):
        finite_graph(size)
    conversion()
    mixed()
    update()
    for colors, size in ((2, 4), (3, 4), (4, 3)):
        for contrast in (-.5/(colors-1), .5):
            graph_bound(colors, size, contrast)
    for contrast in (-.6, .6):
        binary(contrast)
    print("All finite diagnostics passed.")
