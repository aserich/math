"""Finite diagnostics for the identities in the sockets paper.

Run with Python 3.10 or later. No downloaded data or nonstandard libraries.
Source labels in sockets.tex map to tests as follows.
    eq:15   perspective                 eq:18   ascent
    eq:30   deterministic_slices        eq:34   insertion_gain
    eq:39   insertion_gain              eq:42   pinned_increment (unary case)
    eq:45   regroup                     eq:46   factor
    eq:49   conversion                  eq:met  parity
Logs are natural unless a check explicitly uses bits.
"""
from fractions import Fraction
from itertools import permutations, product
from math import exp, factorial, fsum, log, prod
from random import Random

SEED = 144141
TOL = 2e-11
LN2 = log(2)


def near(x, y):
    if not abs(x - y) <= TOL:
        raise AssertionError((x, y))


def nonnegative(x):
    if not x >= -TOL:
        raise AssertionError(x)


def xlog(x):
    return x * log(x) if x else 0.0


def entropy(ps):
    return -fsum(map(xlog, ps))


def binary(p):
    return (1 - p, p)


def h(p):
    return entropy(binary(p))


def perspective(rng):
    # A random joint law couples two prior draws. Its marginals are the
    # priors. Pairing outputs coarsens a channel and couples its two laws
    # of likelihood vectors by conditional expectation.
    def normalize(row):
        return [v / sum(row) for v in row]

    def gap(a, b, t):
        z = t*a + (1-t)*b
        g = t*xlog(a) + (1-t)*xlog(b) - xlog(z)
        q = t*a/z if z else 0
        near(g, z * (-h(q) - q*log(t) - (1-q)*log(1-t)))
        nonnegative(g)
        return g

    for _ in range(512):
        joint = normalize([rng.randrange(6) for _ in range(8)] + [1])
        p = [sum(joint[i:i+3]) for i in (0, 3, 6)]
        q = [sum(joint[i::3]) for i in range(3)]
        channel = [normalize([rng.randrange(6) for _ in range(4)] + [1, 0])
                   for _ in range(3)]
        ref = normalize([rng.randrange(1, 9) for _ in range(6)])
        t = rng.randrange(1, 16) / 16
        partition = ((0, 1), (2, 3), (4, 5))
        groups = [0.0, 0.0]
        for group in partition:
            fine = a = b = mass = 0.0
            for y in group:
                u, v = (sum(pr[i]*channel[i][y] for i in range(3))
                        for pr in (p, q))
                fine += ref[y]*gap(u/ref[y], v/ref[y], t)
                a, b, mass = a+u, b+v, mass+ref[y]
            coarse = mass*gap(a/mass, b/mass, t)
            nonnegative(fine - coarse)
            groups[0] += fine
            groups[1] += coarse
        # Compare with the Jensen gap of the gain *difference*,
        # calculated directly from the two predictive output laws.
        def difference(prior):
            pred = [sum(a*b for a, b in zip(prior, column)) for column in zip(*channel)]
            fine = sum(a*log(a/b) for a, b in zip(pred, ref) if a)
            coarse = 0.0
            for pair in partition:
                mass = sum(pred[y] for y in pair)
                if mass:
                    coarse += mass*log(mass/sum(ref[y] for y in pair))
            return fine-coarse

        mix = [t*a+(1-t)*b for a, b in zip(p, q)]
        near(groups[0]-groups[1], t*difference(p)+(1-t)*difference(q)-difference(mix))
        nonnegative(groups[0] - groups[1])
    print("Lemma 6: 512 prior couplings, perspective identity and coarsening")


# A channel w lists Pr(output = 1 | inputs) in lexicographic input order.
# A report is a list of (reference, probability given 0, probability given 1).
# A belief law consists of (probability of input 1, mass) pairs.
def report(u, v):
    return [(0.5, 1-u, 1-v), (0.5, u, v)]


def mixture(weighted):
    return [(s*r, s*u, s*v) for s, channel in weighted if s
            for r, u, v in channel]


def observe(p, *reports):
    # Enumerate joint outcomes, including the public channel choices.
    gain = uncertainty = 0.0
    law = []
    for outcomes in product(*reports):
        r, u, v = map(prod, zip(*outcomes))
        a, b = (1-p)*u, p*v
        z = a+b
        if z:
            gain += z*log(z/r)
            uncertainty += xlog(z)-xlog(a)-xlog(b)
            law.append((b/z, z))
    near(fsum(s for _, s in law), 1)
    near(fsum(q*s for q, s in law), p)
    return gain, uncertainty, law


def slice_at(w, i, q):
    a, b, c, d = w
    if i == 1:
        b, c = c, b
    return report((1-q)*a + q*b, (1-q)*c + q*d)


def factor(w, p, q):
    # Direct posterior on the four ordered input pairs, with impossible
    # observations discarded. Compute mutual informations from likelihoods
    # independently of the posterior entropy calculation.
    prior = [a*b for a, b in product(binary(p), binary(q))]
    gain = tc = joint_info = individual = 0.0
    for likelihood in (w, [1-u for u in w]):
        weights = [x*y for x, y in zip(prior, likelihood)]
        z = sum(weights)
        if not z:
            continue
        gain += z*log(2*z)
        tc -= z*entropy(u/z for u in weights)
        joint_info += sum(u*log(v/z) for u, v in zip(weights, likelihood) if u)
        for groups in (((0, 1), (2, 3)), ((0, 2), (1, 3))):
            a, b = [sum(weights[i] for i in g) for g in groups]
            tc += z*entropy((a/z, b/z))
            for u, g in zip((a, b), groups):
                if u:
                    individual += u*log(u/(z*sum(prior[i] for i in g)))
    near(tc, joint_info-individual)
    nonnegative(tc)
    return gain, tc


def average_factor(w, laws):
    H = T = 0.0
    for (p, s), (q, r) in product(*laws):
        g, tc = factor(w, p, q)
        H += s*r*g
        T += s*r*tc
    return H, T


def slices(w, laws):
    return [mixture((s, slice_at(w, i, q)) for q, s in laws[1-i])
            for i in range(2)]


def routed(D, t):
    return mixture([(1-t, [(1, 1, 1)]), (t/2, D[0]), (t/2, D[1])])


def pairing(laws, D):
    return fsum(s*observe(p, channel)[0] for law, channel in zip(laws, D)
                for p, s in law)


def tilt(p, r):
    # A mean-preserving spread that also works for p = 0 or 1.
    return [(q, s) for q, s in ((p, 1-r), (0, r*(1-p)), (1, r*p)) if s]


def conversion(w, roots, locals_, laws, t):
    # Two distinct owners share a pool, ordered binary factor, independent
    # masks. The two message laws need only have the correct routed means.
    m = sum(roots)/2
    for law in laws:
        near(sum(p*s for p, s in law), m)
    H, T = average_factor(w, laws)
    D = slices(w, laws)
    E = routed(D, t)
    F = G = A0 = 0.0
    for p, local in zip(roots, locals_):
        g, uncertainty, _ = observe(p, local, E)
        G += uncertainty
        F += g
        A0 += sum(s*observe(i, local)[0] for i, s in enumerate(binary(p)))
    A = sum(a*b*(LN2-h(u)) for (a, b), u in
            zip(product(binary(m), repeat=2), w))
    # Known-input divergence M_i for each distinguished label.
    M = pairing([tilt(m, 1)]*2, D)
    near(T, (A-H)-(M-2*H))
    near(G, sum(map(h, roots))-A0-t*M+F)
    J = (F-t*H)/2
    near((G-t*T)/2, J+(sum(map(h, roots))-A0-t*A)/2)


def ascent(w, root, local, t, reveal):
    # One state feeds both sockets. Starting at the least or greatest
    # law of this mean guarantees comparability with the actual update.
    mu = [tilt(root, reveal)]*2
    D = slices(w, mu)
    E = routed(D, t)
    F = observe(root, local, E, E)[0]
    nu = [observe(root, local, E)[2]]*2
    D1 = slices(w, nu)
    E1 = routed(D1, t)
    F1 = observe(root, local, E1, E1)[0]
    H, H1 = (average_factor(w, law)[0] for law in (mu, nu))
    a = H1-H-(pairing(nu, D)-pairing(mu, D))
    b = F1-F-t*(pairing(nu, D1)-pairing(nu, D))
    nonnegative(a)
    nonnegative(b)
    near((F1-t*H1)-(F-t*H), t*a+b)


def deterministic_slices(w, mu, old):
    # Replace positions 0 and 1 in order. A maximum over the actual
    # finite support already dominates the hybrid average at each step.
    rhs = 0.0
    for i, other in enumerate((old[1], mu[0])):
        def value(law, q):
            return sum(s*observe(p, slice_at(w, i, q))[0] for p, s in law)
        rhs += max(value(mu[i], q)-value(old[i], q) for q, _ in other)
    nonnegative(rhs-(average_factor(w, mu)[0]-average_factor(w, old)[0]))


def insertion_gain(w, root, local, laws, t):
    # Build the three restored output rows directly. Row zero always
    # sees old inputs, and a live preimage plugs in the common new bit.
    def row(symbol):
        if symbol is None:
            def output(p, q):
                y = sum(u*a*b for u, (a, b) in
                        zip(w, product(binary(p), binary(q))))
                return report(y, y)
            return mixture((s*r, output(p, q))
                           for (p, s), (q, r) in product(*laws))
        return mixture((s, slice_at(w, symbol, q))
                       for q, s in laws[1-symbol])

    old = row(None)
    before = observe(root, old, old)[0]
    options = [(None, 1-t), (0, t/2), (1, t/2)]
    # Center p^2 at each of the two trial laws and average by routing.
    center = sum(s*p*p/2 for law in laws for p, s in law)

    def test(law):
        return sum(s*(p*p-center) for p, s in law)

    after = statistic = 0.0
    for (i, a), (j, b) in product(options, repeat=2):
        if a*b:
            gain, _, posterior = observe(root, local, old, row(i), row(j))
            after += a*b*gain
            statistic += a*b*((i is None)+(j is None))*test(posterior)
    H = average_factor(w, laws)[0]
    E = routed(slices(w, laws), t)
    F = observe(root, local, E, E)[0]
    near(after-before, F+(1-2*t)*H)
    near(after-before, (F-t*H)+(1-t)*H)
    cavity = observe(root, local, E)[2]
    near(statistic, 2*(1-t)*test(cavity))


def regroup(roots, locals_, unary, zero, laws, t):
    # Two unary factors and a zero-input factor. A grouped slice also
    # reports the other unary output and the constant-channel output.
    zero_report = report(zero, zero)

    def predicted(i, p):
        a, b = unary[i]
        return (1-p)*a+p*b

    def grouped_slice(i, q):
        # The distinguished input affects only the first of three outputs.
        c = predicted(1-i, q)
        outputs = product(report(*unary[i]), report(c, c), zero_report)
        return [tuple(map(prod, zip(*obs))) for obs in outputs]

    grouped = [mixture((s, grouped_slice(i, q)) for q, s in laws[1-i])
               for i in range(2)]
    separate = [report(*v) for v in unary]
    F = sum(observe(p, L, routed(separate, t))[0] for p, L in zip(roots, locals_))
    grouped_F = sum(observe(p, L, routed(grouped, t))[0]
                    for p, L in zip(roots, locals_))
    grouped_H = 0.0
    for (p, s), (q, r) in product(*laws):
        a, b = predicted(0, p), predicted(1, q)
        grouped_H += s*r*observe(0, report(a, a), report(b, b), zero_report)[0]
    near(grouped_F-t*grouped_H, F+t*(LN2-h(zero)))


def trials(rng):
    def draw():
        return rng.randrange(9)/8

    for j in range(240):
        w = [draw() for _ in range(4)]
        roots = [draw(), draw()]
        locals_ = [report(draw(), draw()) for _ in range(2)]
        m = sum(roots)/2
        # Include asymmetric two-point posterior laws as well as spreads
        # supported on the mean and the endpoints.
        if j % 3:
            laws = [observe(m, report(draw(), draw()))[2] for _ in range(2)]
        else:
            laws = [tilt(m, draw()), tilt(m, draw())]
        old = [tilt(draw(), draw()), tilt(draw(), draw())]
        t = (0, 1, draw(), draw())[j % 4]
        conversion(w, roots, locals_, laws, t)
        ascent(w, m, locals_[0], t, (j//4) % 2)
        deterministic_slices(w, laws, old)
        regroup(roots, locals_, [w[:2], w[2:]], draw(), old, t)
        if j < 32:
            insertion_gain(w, m, locals_[0], old, t)
    print("240 trials each: routed entropy conversion, ascent, deterministic slices, regrouping")
    print("32 insertion gain and centered posterior comparisons")


def parity():
    # Compute the expected KL divergence from each parity-conditioned
    # table to its product of marginals. Compare to the bias formula
    # pointwise, before any averaging over independent belief laws.
    cases = 0
    for degree in range(6):
        words = list(product((0, 1), repeat=degree))
        for ps in product((0, 0.25, 0.5, 0.75, 1), repeat=degree):
            table = [(word, prod(binary(p)[x] for p, x in zip(ps, word)))
                     for word in words]
            direct = 0.0
            bias = [1-2*p for p in ps]
            for y in (0, 1):
                group = [(x, s) for x, s in table if s and sum(x) % 2 == y]
                mass = sum(s for _, s in group)
                near(mass, (1+(-1)**y*prod(bias))/2)
                if mass:
                    marginals = [binary(sum(s*x[i] for x, s in group)/mass)
                                 for i in range(degree)]
                    for word, s in group:
                        independent = prod(m[x] for m, x in zip(marginals, word))
                        direct += s*log(s/(mass*independent))/LN2
            def b(z):
                return h((1+prod(z))/2)/LN2
            formula = (sum(b(bias[:i]+bias[i+1:]) for i in range(degree))
                       - (degree-1)*b(bias))
            near(direct, formula)
            cases += 1
    print(f"Corollary 3: parity and direct total correlation, {cases} inputs, degrees 0-5")


def cosets():
    values = []
    for syndrome in (0, 1):
        cost = 0.0
        for y in product((0, 1), repeat=2):
            # Two equiprobable words conditioned on the public syndrome.
            weights = [0.5*prod(binary(x/2)[obs] for x, obs in zip(word, y))
                       for word in ((0, syndrome), (1, 1-syndrome))]
            if sum(weights):
                cost += sum(weights)*entropy(u/sum(weights) for u in weights)
        values.append(cost/LN2)
    near(values[0], 5*h(1/5)/(8*LN2))
    near(values[1], 0.5)
    print(f"Z-channel conditional bits per pair: even {values[0]:.10f}, odd {values[1]:.10f}")


def derangements():
    # Relabel copies by the first of two lift permutations. For a simple
    # lift the second permutation must avoid every diagonal entry.
    d0, d1 = 1, 0
    for n in range(1, 19):
        if n > 1:
            d0, d1 = d1, (n-1)*(d0+d1)
        if n <= 8:
            count = sum(all(i != v for i, v in enumerate(p))
                        for p in permutations(range(n)))
            assert count == d1
        chance = Fraction(d1, factorial(n))
        assert chance == sum(Fraction((-1)**i, factorial(i)) for i in range(n+1))
        assert abs(float(chance)-exp(-1)) <= 1/factorial(n+1) + 1e-15
    near(float(chance), exp(-1))
    print("Double-edge lift: permutations through n=8, inclusion-exclusion through n=18, limit 1/e")


def rare_reports():
    # The count is public. Enumerate the deterministic zero-input
    # channel against the fair product reference. For n > 4 preserve
    # only the single outcome of positive predictive mass.
    for n in (1, 2, 3, 4, 8, 16, 32, 64):
        divergence = conditional = 0.0
        for reports, mass in ((0, 1-1/n), (n*n, 1/n)):
            alphabet = range(2**reports) if n <= 4 else (0,)
            for output in alphabet:
                joint = [0.5*mass*(output == 0) for _ in range(2)]
                prob = sum(joint)
                if prob:
                    # Include exactly the same count law under the reference.
                    log_reference = log(mass)-log(2**reports)
                    divergence += prob*(log(prob)-log_reference)
                    conditional += prob*entropy(v/prob for v in joint)
        near(conditional, LN2)
        near(divergence/n, LN2)
    print("Rare reports: extra expected divergence log(2) per variable, no entropy change")


def matchings(sources, targets, tags):
    # Enumerate arbitrary pool-preserving bijections of the given sets.
    pools = sorted(set(tags))
    def split(items, pool):
        return [i for i in items if tags[i % len(tags)] == pool]
    blocks = [split(sources, c) for c in pools]
    choices = [permutations(split(targets, c)) for c in pools]
    for lists in product(*choices):
        yield {s: t for block, dest in zip(blocks, lists)
               for s, t in zip(block, dest)}


def insertion_table():
    # Number old live rows 0,...,k-1, the empty row k, and the new row
    # last. Generate completions separately by fixing the prescribed
    # preimages and matching all remaining sources to the old targets.
    total = 0
    for tags in ((0,), (0, 0), (0, 1), (0, 1, 2)):
        k = len(tags)
        old = range(k*(k+1))
        new = range(len(old), len(old)+k)
        full = range(len(old)+k)
        choices = [[None]+[i for i in range(k) if tags[i] == tag] for tag in tags]
        for symbols in product(*choices):
            fixed = {(k*k+j if i is None else j*k+i): new[j]
                     for j, i in enumerate(symbols)}
            free = [s for s in full if s not in fixed]
            completions = {tuple(m[s] for s in free) for m in matchings(free, old, tags)}
            for e in matchings(old, old, tags):
                m = e.copy()
                for j, i in enumerate(symbols):
                    z = k*k+j
                    m[new[j]] = e[z]
                    if i is None:
                        m[z] = new[j]
                    else:
                        g = j*k+i
                        m[z] = e[g]
                        m[g] = new[j]
                assert all(m[s] == d for s, d in fixed.items())
                # A duplicate, wrong pool or missing destination fails here.
                completions.remove(tuple(m[s] for s in free))
                total += 1
            assert not completions
    print(f"Lemma 17: {total} insertion-table completions, no omissions or duplicates")


def pinned_increment():
    # A solvable instance of the size-increment *bound*, not a test of
    # its uniform o(1). Uniform fair labels, a null local experiment and
    # one unary noiseless report with fair reference. Thus C_* = 0.
    # A pin costs one bit exactly when it duplicates a revealed label.
    def cost(size, empty, N):
        live = set(range(size-empty))
        mean = Fraction()
        for j in range(N):
            repeated = sum(j-len(set(pins)-live)
                           for pins in product(range(size), repeat=j))
            seen = Fraction(repeated, size**j)
            near(float(seen), j-empty*(1-(1-1/size)**j))
            mean += seen/N
        return float(mean)*LN2

    cases = 0
    for n in range(2, 9):
        for r in range(1, n):
            for N in range(1, min(n, 4)+1):
                diff = cost(n+1, r, N)-cost(n, r, N)
                # Here L_t <= (1-t) log(2), so zero centered tests
                # suffice near full occupancy. C_pin = 4 |S| = 8.
                nonnegative(8*N/(n+1)-r/(n+1)*diff)
                cases += 1
    print(f"Size increment: {cases} unary disclosure grids, n=2-8")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(f"Finite checks, seed {SEED}, absolute tolerance {TOL:g}")
    rng = Random(SEED)
    perspective(rng)
    trials(rng)
    parity()
    cosets()
    derangements()
    rare_reports()
    insertion_table()
    pinned_increment()


if __name__ == "__main__":
    main()
