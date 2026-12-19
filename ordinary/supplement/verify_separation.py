"""Independent finite witness. Run with Python 3.10 or later, without -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("This check needs assertions enabled")

# A four-coloring of the octahedral graph. Rows of each view are edges.
views = (
    ((0, 1), (2, 3), (4, 5)),
    ((0, 2), (1, 5), (3, 4)),
    ((0, 4), (1, 2), (3, 5)),
    ((0, 5), (1, 3), (2, 4)),
)
V, R, D = range(4), range(3), range(6)
pairs = tuple(combinations(V, 2))
tuples = tuple(product(R, repeat=4))
edges = {e for view in views for e in view}
assert len(edges) == 12
assert all(sorted(x for e in view for x in e) == list(D) for view in views)

# For rho = 1/4, twice the incidence vector makes each raw pair
# score exactly 0 or 1. These are centered-population model inputs.
rho = Q(1, 4)
assert 1 - rho > 0 and 1 + 3 * rho > 0
data = {(v, r): tuple(2 * int(j in views[v][r]) for j in D) for v in V for r in R}
scores = {}
for e in tuples:
    w = sum(rho * sum(x*y for x, y in zip(data[a, e[a]], data[b, e[b]]))
            for a, b in pairs)
    assert w == sum(bool(set(views[a][e[a]]) & set(views[b][e[b]])) for a, b in pairs)
    scores[e] = w

# Exact primal and dual bounds on ordinary LP value.
stars = [tuple(next(r for r in R if k in views[v][r]) for v in V) for k in D]
assert len(set(stars)) == 6
assert set(stars) == {e for e in tuples if scores[e] == 6}
assert all(sum(Q(1, 2) for e in stars if e[v] == r) == 1 for v in V for r in R)
assert sum(scores[e]/2 for e in stars) == 18
assert max(scores.values()) == 6  # each row price can be 3/2

# The six positive columns force all masses to be one half. Every
# vertex lies in a triangle and each edge gives x_i + x_j = 1.
triangles = [s for s in combinations(D, 3) if set(combinations(s, 2)) <= edges]
assert len(triangles) == 8
assert {i for t in triangles for i in t} == set(D)
triples = [tuple((v, r) for v in V for r in R if set(views[v][r]) <= set(t))
           for t in triangles]
assert all(len({v for v, _ in t}) == len(t) == 3 for t in triples)

# Verify the needed majority bound on all 15 set partitions.
def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n-1):
        yield p + (frozenset([n-1]),)
        for i in range(len(p)):
            yield p[:i] + (p[i] | {n-1},) + p[i+1:]

parts = tuple(partitions(len(V)))
assert len(parts) == 15
for t in triples:
    for p in parts:
        assert sum(sum(v in block for v, _ in t) >= 2 for block in p) <= 1
hits = {e: sum(sum(e[v] == r for v, r in t) >= 2 for t in triples) for e in tuples}
assert all(2*scores[e] <= 8 + hits[e] for e in tuples)
upper = Q(8*3 + len(triples), 2)
assert upper == 16

# Any integral matching induces a valid partition at each reference tuple.
integer = [tuple(zip(R, *cols)) for cols in product(permutations(R), repeat=3)]
assert len(integer) == 216
opt, best = max((sum(scores[e] for e in plan), plan) for plan in integer)
assert opt == upper
for y in tuples:
    split = tuple(frozenset(v for v in V if y[v] == e[v]) for e in best)
    assert frozenset(filter(bool, split)) in {frozenset(p) for p in parts}
print(f"Checked {len(tuples)} tuples, {len(parts)} partitions and {len(integer)} integer matchings.")
print("Tuple counts by (pair points, triangle hits)", sorted(Counter(
    (int(scores[e]), hits[e]) for e in tuples).items()))
print("Unique ordinary optimum 18 with mass 1/2 on each of", stars)
print("Partition and integer optima", opt, "attained by", best)
