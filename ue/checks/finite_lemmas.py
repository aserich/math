"""Small exact checks of the finite arguments. No asymptotic inference."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from random import Random


@lru_cache(None)
def subsets(n):
    return tuple(frozenset(s) for j in range(n + 1) for s in combinations(range(n), j))


def internal(rows, s):
    return tuple(e for e, row in enumerate(rows) if all(i in s for i in row))


@lru_cache(12000)
def optimum(n, supports):
    scores = {s: sum(r <= s for r in supports) - len(s) for s in subsets(n)}
    value = max(scores.values())
    star = frozenset().union(*(s for s, v in scores.items() if v == value))
    assert scores[star] == value
    return value, star


def increments():
    """Exhaust mixed lists, then append each ordered row with its multiplicity."""
    n = 3
    draws = {k: list(map(frozenset, product(range(n), repeat=k))) for k in (1, 3)}
    cases = 0
    for m, j in product(range(3), repeat=2):
        for rows in product(*([draws[3]] * m + [draws[1]] * j)):
            value, star = optimum(n, rows)
            for k, choices in draws.items():
                gains = 0
                for r in choices:
                    new, enlarged = optimum(n, rows + (r,))
                    assert star <= enlarged and new - value == int(r <= star)
                    gains += new - value
                    cases += 1
                assert Q(gains, n**k) == Q(len(star), n)**k
    for j in range(6):
        total = 0
        for rows in product(draws[1], repeat=j):
            value, star = optimum(n, rows)
            assert star == frozenset().union(*rows)
            total += value
        assert Q(total, n**j) == j - n + n * Q(n - 1, n)**j
    print("Ordinary and unary insertions on three vertices:", cases)


def allocate(n, rows, b, step, rounds):
    """Run from zero. Integrate exactly on the intervals between price levels."""
    vertices = range(n)
    flat = sum(rows, ())
    record = [[] for _ in flat]
    price = (Q(0),) * n
    total = [0] * n
    levels = []
    payoff = Q(0)
    for t in range(rounds):
        votes = [0] * n
        for e, row in enumerate(rows):
            winner = min(range(3), key=lambda j: price[row[j]])
            votes[row[winner]] += 1
            for j, i in enumerate(row):
                record[3 * e + j].append((price[i], j == winner))
        # A threshold z in (previous, zeta] gives the set at zeta.
        previous = integral = Q(0)
        for zeta in sorted(set(price) | {Q(1)}):
            if zeta == 0:
                continue
            s = frozenset(i for i in vertices if price[i] >= zeta)
            indices = internal(rows, s)
            score = len(indices) - b * len(s)
            levels.append((t, zeta, s, indices, score))
            integral += (zeta - previous) * score
            previous = zeta
        assert integral == sum(price[i] * (votes[i] - b) for i in vertices)
        payoff += integral
        for i in vertices:
            total[i] += votes[i]
        price = tuple(min(Q(1), max(Q(0), price[i] + step * (votes[i] - b)))
                      for i in vertices)

    loads = tuple(Q(x, rounds) for x in total)
    assert sum(loads) == len(rows)
    overload = sum(max(Q(0), x - b) for x in loads)
    error = n / (2 * step * rounds) + step / 2 * sum((flat.count(i) + 1)**2 for i in vertices)
    excess = max(len(internal(rows, s)) - b * len(s) for s in subsets(n))
    best = max(item[-1] for item in levels)
    assert excess <= overload <= payoff / rounds + error <= best + error
    assert best <= excess
    return tuple(map(tuple, record)), loads, overload, error, price, levels


@lru_cache(None)
def rewirings(records):
    classes = defaultdict(list)
    for i, record in enumerate(records):
        classes[record].append(i)
    groups = tuple(tuple(g) for g in classes.values())
    orders = []
    for blocks in product(*(permutations(g) for g in groups)):
        tau = list(range(len(records)))
        for g, block in zip(groups, blocks):
            for i, j in zip(g, block):
                tau[i] = j
        orders.append(tuple(tau))
    assert len(set(orders)) == len(orders) == prod(factorial(len(g)) for g in groups)
    return groups, tuple(orders)


@lru_cache(None)
def matching(groups, orders):
    """Count matches for every binary source and target, including mismatches."""
    words = list(product(range(2), repeat=6))
    profile = {w: tuple(sum(w[j] for j in g) for g in groups) for w in words}
    for w in words:
        freq = Counter(tuple(w[i] for i in tau) for tau in orders)
        ways = prod(factorial(a) * factorial(len(g) - a) for g, a in zip(groups, profile[w]))
        for target in words:
            assert freq[target] == (ways if profile[w] == profile[target] else 0)


def prices():
    n = 3
    tables = list(product(range(n), repeat=6))
    trials = changed = 0
    for b, step, rounds in ((Q(3, 4), Q(1, 2), 1), (Q(3, 4), Q(1, 2), 3),
                            (Q(2, 3), Q(1, 3), 7), (Q(0), Q(2), 2), (Q(1), Q(1, 2), 3)):
        # Each possible rewired table is run independently from zero once.
        runs = {x: allocate(n, (x[:3], x[3:]), b, step, rounds) for x in tables}
        mass = Counter()
        for x, run in runs.items():
            groups, orders = rewirings(run[0])
            matching(groups, orders)
            for tau in orders:
                y = tuple(x[i] for i in tau)
                # Compare records, loads, W, error, final prices and all internal
                # row indices for every positive level at every recorded time.
                assert runs[y] == run
                mass[y] += Q(1, len(orders))
                changed += x != y
                trials += 1
        assert len(mass) == len(tables) and set(mass.values()) == {1}
    print("Admissible rewiring pairs:", trials, "with changed table:", changed)
    print("Record partitions:", matching.cache_info().currsize, "binary word pairs per partition:", 64**2)
    # Force a positive lower bound on the best level score even after the error.
    _, _, w, error, _, _ = allocate(3, ((0, 1, 2),) * 5, Q(1), Q(1, 256), 2048)
    assert w > error
    print("Long run with five parallel rows: overload", w, "error", error)

    # At t=T the prices agree variable by variable but the slots did not
    # transmit these prices. Two unchosen occurrences can then cross a level.
    x = ((0, 1, 2), (1, 4, 3), (2, 0, 3))
    y = ((0, 1, 3), (1, 4, 2), (2, 0, 3))
    runs = [allocate(5, rows, Q(1, 2), Q(1), 1) for rows in (x, y)]
    assert runs[0] == runs[1] and runs[0][0][2] == runs[0][0][5]
    s = {i for i, p in enumerate(runs[0][4]) if p >= Q(1, 2)}
    assert s == {0, 1, 2} and internal(x, s) == (0,) and internal(y, s) == ()
    print("Terminal price counterexample: internal row count 1 to 0")


def peeling():
    """Count occurrences, including repeated positions in one row."""
    vertices = range(4)
    words = list(product(range(3), repeat=4))
    checked = Counter()
    for x in product(vertices, repeat=6):
        rows = (x[:3], x[3:])
        for rhs in ((0, 0), (0, 1)):
            def valid(z, e):
                a, b, c = rows[e]
                return (z[a] + z[b] - z[c]) % 3 == rhs[e]

            solutions = [z for z in words if valid(z, 0) and valid(z, 1)]
            for i in vertices:
                degree = x.count(i)
                if degree > 1:
                    continue
                keep = [e for e, row in enumerate(rows) if i not in row]
                # Using z[i]=0 picks one representative of each shorter word.
                smaller = sum(z[i] == 0 and all(valid(z, e) for e in keep) for z in words)
                assert len(solutions) * Q(3)**(2 - 4) == smaller * Q(3)**(len(keep) - 3)
                checked[degree] += 1
    print("Peeling steps: isolated", checked[0], "leaf", checked[1])



def ternary_example():
    # The second row is either identical or has its last two slots exchanged.
    x = ((0, 1, 2), (0, 1, 2))
    y = ((0, 1, 2), (0, 2, 1))
    original = allocate(3, x, Q(1, 2), Q(1), 1)
    assert original == allocate(3, y, Q(1, 2), Q(1), 1)
    records, loads = original[:2]
    assert records[4] == records[5] and loads == (2, 0, 0)
    base = {(a, b, c) for a, b, c in product(range(3), repeat=3) if (a + b - c) % 3 == 0}
    swapped = {(a, c, b) for a, b, c in base}
    assert len(base) == 9 and base & swapped == {(0, b, b) for b in range(3)}
    print("Ternary equations: identical rows 9 solutions, transposed second row 3")

    # Compare both sides of the matching identity at each type and profile.
    # Enumerate permutations of labeled occurrences even for repeated variables.
    flat = sum(x, ())
    groups, orders = rewirings(records)

    def profile(word):
        return tuple(tuple(sorted(word[i] for i in g)) for g in groups)

    actual = Counter()
    variables = Counter()
    clauses = Counter(profile(u + v) for u, v in product(base, repeat=2))
    for z in product(range(3), repeat=3):
        word = tuple(z[i] for i in flat)
        key = tuple(sorted(z)), profile(word)
        variables[key] += 1
        for tau in orders:
            moved = tuple(word[i] for i in tau)
            if moved[:3] in base and moved[3:] in base:
                actual[key] += 1
    totals = Counter()
    for tau in orders:
        table = tuple(flat[i] for i in tau)
        zcount = sum(all((z[table[j]] + z[table[j+1]] - z[table[j+2]]) % 3 == 0
                         for j in (0, 3)) for z in product(range(3), repeat=3))
        totals[zcount] += 1
    assert totals == {9: 32, 3: 16} and sum(actual.values()) == 7 * len(orders)
    print("Ternary orbit: 32 permutations with 9 solutions, 16 with 3, mean 7")
    for key, size in variables.items():
        _, hist = key
        factor = prod(Q(prod(factorial(k) for k in Counter(h).values()), factorial(len(h)))
                      for h in hist)
        assert Q(actual[key], len(orders)) == size * clauses[hist] * factor
    print("Ternary profile identity:", len(variables), "type-profile pairs,",
          len(orders), "permutations per labeling")


def predicates(q):
    """Two UE relations sharing zero, with the second law varying by alphabet."""
    group = list(permutations(range(3)))

    def compose(a, b):
        return group.index(tuple(group[a][i] for i in group[b]))

    def second(a, b, c):
        if q == 6:
            return compose(compose(a, b), c) == 0
        if q == 4:
            return a ^ b ^ c == 0
        return (a - b + c) % q == 0

    rules = []
    for test in (lambda a, b, c: (a + b + c) % q == 0, second):
        words = {w for w in product(range(q), repeat=3) if test(*w)}
        assert (0, 0, 0) in words and len(words) == q**2
        for i in range(3):
            assert len({w[:i] + w[i+1:] for w in words}) == q**2
        rules.append(words)
    return rules


class Cycle(Exception):
    """The explored incidence neighborhood is not a tree."""


def zero_balls(n, rows, depth):
    balls = {}
    for root in range(n):
        seen = {root}
        used = set()

        def visit(i, parent, remaining):
            if remaining == 0:
                return True
            bit = False
            for e, row in enumerate(rows):
                if e == parent or i not in row:
                    continue
                if e in used or row.count(i) > 1:
                    raise Cycle
                used.add(e)
                children = []
                for v in row:
                    if v == i:
                        continue
                    if v in seen:
                        raise Cycle
                    seen.add(v)
                    children.append(visit(v, e, remaining - 1))
                # Explore every child and row even if the bit is already known.
                if all(children):
                    bit = True
            return bit

        try:
            if not visit(root, None, depth):
                balls[root] = frozenset(seen)
        except Cycle:
            continue
    return balls


def instances():
    for x in product(range(4), repeat=6):
        yield 3, 4, (x[:3], x[3:])
    rng = Random(277192)
    for q, n, count in ((4, 6, 220), (6, 5, 50), (2, 9, 500)):
        for _ in range(count):
            yield q, n, tuple(tuple(rng.sample(range(n), 3)) for _ in range(rng.randint(1, n+1)))
    for q in (4, 6):
        dense = ((0, 1, 2),) * 4
        yield q, 6, dense + ((0, 3, 4), (1, 4, 5))
        yield q, 6, dense + ((3, 0, 4),)


def flexible_roots():
    rules = {q: predicates(q) for q in (2, 3, 4, 6)}
    cases = roots = nonisolated = pairs = 0
    for q, n, rows in instances():
        cases += 1
        _, star = optimum(n, tuple(map(frozenset, rows)))
        solutions = [z for z in product(range(q), repeat=n)
                     if all((z[a], z[b], z[c]) in rules[q][e % 2]
                            for e, (a, b, c) in enumerate(rows))]
        assert solutions
        for depth in (1, 2, 3):
            balls = zero_balls(n, rows, depth)
            assert star.isdisjoint(balls)
            for i, ball in balls.items():
                # Freeze both the exterior and every variable of the maximizer.
                fixed = [j for j in range(n) if j not in ball or j in star]
                counts = Counter((tuple(z[j] for j in fixed), z[i]) for z in solutions)
                for (boundary, _), value in counts.items():
                    assert all(counts[boundary, a] == value for a in range(q))
                roots += 1
                nonisolated += len(ball) > 1
            for i, j in combinations(balls, 2):
                if balls[i].isdisjoint(balls[j]):
                    joint = Counter((z[i], z[j]) for z in solutions)
                    assert len(joint) == q*q and len(set(joint.values())) == 1
                    pairs += 1
    print("Flexible roots: tables", cases, "depth-root checks", roots,
          "nonisolated", nonisolated, "disjoint pairs", pairs)


def core_example():
    rows = ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5), (6, 7, 0), (6, 7, 1)) + ((8, 9, 10),) * 5
    assert min(sum(row.count(i) for row in rows) for i in range(11)) >= 2
    assert optimum(11, tuple(map(frozenset, rows))) == (2, {8, 9, 10})
    print("Core example: all 11 vertices in the core, 3 in the largest maximizer")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    prices()
    increments()
    peeling()
    ternary_example()
    core_example()
    flexible_roots()
