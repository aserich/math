"""Small exact checks for the two random lifts in Sections 1 and 2.

For independent fair inputs and exact linear observations, the conditional
entropy in bits equals the dimension of a nonempty affine fibre. Compute it
by binary elimination, independently of the component and cycle counts.
"""
from fractions import Fraction as Q
from itertools import permutations, product


def nullity(width, rows):
    pivots = {}
    for value in rows:
        while value:
            j = value.bit_length() - 1
            if j not in pivots:
                pivots[j] = value
                break
            value ^= pivots[j]
    return width - len(pivots)


def components(n, maps):
    # Relabel right vertices to make the first matching the identity.
    # After contracting it we just count orbits on n indices.
    unseen = set(range(n))
    count = 0
    while unseen:
        todo = [unseen.pop()]
        count += 1
        while todo:
            i = todo.pop()
            for perm in maps:
                if perm[i] in unseen:
                    todo.append(perm[i])
                    unseen.remove(perm[i])
    return count


def triple(n, group):
    total = 0
    for p, q in product(group, repeat=2):
        checks = [(1 << i) ^ (1 << (n + perm[i]))
                  for perm in (range(n), p, q) for i in range(n)]
        bits = nullity(2*n, checks)
        assert bits == components(n, (p, q))
        total += bits
    return Q(total, len(group)**2)


def punctured(n, group):
    # Normalize one edge at a and the edge at b to the identity.
    # As a concrete local channel, reveal each b independently with
    # probability 1/2, by enumerating every mask with equal weight.
    total = 0
    for p in group:
        checks = [(1 << i) ^ (1 << p[i]) ^ (1 << (i+n)) for i in range(n)]
        for mask in range(1 << n):
            local = [1 << (n+i) for i in range(n) if mask & (1 << i)]
            total += nullity(2*n, checks + local)
    mean = Q(total, len(group) * (1 << n))
    # A cycle gives one additional free bit exactly when all of its b
    # labels are observed. The expected number of length-j cycles is 1/j.
    assert mean == Q(n, 2) + sum(Q(1, j*2**j) for j in range(1, n+1))
    return mean


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Exact expected bits per variable")
    print("copies  three matchings  punctured pair")
    for n in range(1, 6):
        group = list(permutations(range(n)))
        first = triple(n, group)
        second = punctured(n, group)
        print(f"{n:>6}  {str(first/(2*n)):>15}  {str(second/(2*n)):>14}")


if __name__ == "__main__":
    main()
