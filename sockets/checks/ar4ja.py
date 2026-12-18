"""Enclose the BEC MAP entropy threshold for uniform random lifts of AR4JA.

Lentmaier et al., ITA 2009, Example 3, (12). Column 2 is punctured.
All scalar messages are integers in units of 1/Q. No symmetry between
parallel edges is imposed. The proof of the small-box cutoff is in §2.2.
"""
from math import prod

Q = 10**15
BASE = ((1, 2, 0, 0, 0), (0, 3, 1, 1, 1), (0, 1, 2, 1, 2))
edges = [(r, a) for r, row in enumerate(BASE)
         for a, n in enumerate(row) for _ in range(n)]
checks = [[i for i, (r, _) in enumerate(edges) if r == j] for j in range(3)]
bits = [[i for i, (_, a) in enumerate(edges) if a == j] for j in range(5)]
E = len(edges)


def scaled(p, n, up):
    """Floor or ceiling of Q times p / Q**n."""
    den = Q**(n - 1)
    return -(-p // den) if up else p // den


def evaluate(eps, x, up):
    """Round the update and the sum of site entropies in the same direction."""
    noise = (eps, Q, eps, eps, eps)
    y = [Q - scaled(prod(Q - x[j] for j in checks[r] if j != i),
                    len(checks[r]) - 1, not up)
         for i, (r, _) in enumerate(edges)]
    new = [scaled(noise[a] * prod(y[j] for j in bits[a] if j != i),
                  len(bits[a]), up) for i, (_, a) in enumerate(edges)]
    sites = sum(scaled(noise[a] * prod(y[j] for j in I), len(I) + 1, up)
                for a, I in enumerate(bits))
    return new, sites


def cost(x, up):
    """Sum of probabilities of at least two erasures, increasing in x."""
    total = 0
    for I in checks:
        zero = prod(Q - x[j] for j in I)
        one = sum(x[i] * prod(Q - x[j] for j in I if j != i) for i in I)
        total += scaled(Q**len(I) - zero - one, len(I), up)
    return total


def exclude(eps):
    """Cover the whole cube. Every fixed point other than decoding has G < 0."""
    todo = [([0] * E, [Q] * E)]
    empty = small = negative = splits = 0
    while todo:
        lo, hi = todo.pop()
        for _ in range(14):
            # A fixed point belongs to the box and to its monotone image bounds.
            lo = list(map(max, lo, evaluate(eps, lo, False)[0]))
            hi = list(map(min, hi, evaluate(eps, hi, True)[0]))
            if any(a > b for a, b in zip(lo, hi)):
                empty += 1
                break
        else:
            if 125 * max(hi[1:]) < Q:  # omit only the degree-one bit
                small += 1
            elif evaluate(eps, hi, True)[1] < cost(lo, False):
                negative += 1
            else:
                j = max(range(E), key=lambda i: hi[i] - lo[i])
                mid = (lo[j] + hi[j]) // 2
                if mid == lo[j]:
                    raise ArithmeticError("unresolved box")
                # Both children include their common face.
                todo.append((lo, hi[:j] + [mid] + hi[j+1:]))
                todo.append((lo[:j] + [mid] + lo[j+1:], hi))
                splits += 1
    if empty + small + negative != splits + 1:
        raise ArithmeticError("incomplete cover")
    print(f"Lower endpoint: {splits} splits, {empty} empty, "
          f"{small} decoding, {negative} strictly negative.")


def exhibit(eps):
    """An invariant box contains a fixed point. Enclose its value from below."""
    lo = [Q * ((85, 80, 80)[r] if a == 1 else 48) // 100 for r, a in edges]
    hi = [Q] * E
    for _ in range(120):
        a, b = evaluate(eps, lo, False)[0], evaluate(eps, hi, True)[0]
        if not all(l <= x <= y <= h for l, x, y, h in zip(lo, a, b, hi)):
            raise ArithmeticError("box is not invariant")
        lo, hi = a, b
    gain = evaluate(eps, lo, False)[1] - cost(hi, True)
    if gain <= 0:
        raise ArithmeticError("positive value not certified")
    print(f"Upper endpoint: G >= {gain}/{Q} bits per base copy.")


if __name__ == "__main__":
    low, high = 4997307252, 4997307253
    exclude(low * (Q // 10**10))
    exhibit(high * (Q // 10**10))
    print(f"MAP entropy threshold: 0.{low} < epsilon_MAP < 0.{high}")
