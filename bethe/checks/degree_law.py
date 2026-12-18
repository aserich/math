"""Section 7.3. Exact percolation witnesses and a numerical Bethe check."""
from fractions import Fraction as F
from math import expm1, fsum, log, log1p
from collections import Counter

Q, W = F(3, 2), F(3, 4)
THETA = W / (Q + W)


def bouquet(lengths):
    """Subdivide loops based at 0. Each loop contributes two distinct ports."""
    edges = []
    n = 1
    for length in lengths:
        path = [0, *range(n, n + length - 1), 0]
        edges.extend(zip(path, path[1:]))
        n += length - 1
    degrees = Counter(v for edge in edges for v in edge)
    assert n == 5 and len(edges) == 8
    assert sorted(degrees.values()) == [2, 2, 2, 2, 8]
    return edges


def pressure(edges):
    """Largest fixed point on a universal cover, using one message per port.

    The floating-point iteration is a cross-check. The exact inequalities in
    main() establish the strict ordering without a stopping tolerance.
    """
    n = 5
    q, w, theta = map(float, (Q, W, THETA))
    c = q - 1
    ports = [p for i, j in edges for p in ((i, j), (j, i))]
    incoming = [[k for k, (_, j) in enumerate(ports) if j == i]
                for i in range(n)]
    # m = (exp(u) - 1)/(exp(u) + c). Start at u = infinity.
    m = [1.0] * len(ports)
    for step in range(10000):
        g = [log1p(c * theta * x) - log1p(-theta * x) for x in m]
        new = []
        for k, (i, _) in enumerate(ports):
            t = expm1(fsum(g[j] for j in incoming[i] if j != (k ^ 1)))
            new.append(t / (q + t))
        err = max(abs(x - y) for x, y in zip(m, new))
        m = new
        if err < 2e-15:
            break
    else:
        raise AssertionError("message iteration did not converge")
    # Divide out the disordered factors first. Evaluate the two-spin
    # site normalizers and one edge normalizer per undirected edge.
    sites = []
    for ids in incoming:
        plus = minus = 1.0
        for j in ids:
            plus *= 1 + c * theta * m[j]
            minus *= 1 - theta * m[j]
        sites.append(log((plus + c * minus) / q))
    links = [log1p(c * theta * m[k] * m[k + 1])
             for k in range(0, len(ports), 2)]
    b0 = log(q) + len(edges) / n * (log1p(w / q) - log1p(w))
    return b0, b0 + (fsum(sites) - fsum(links)) / n


def main():
    left = bouquet((2, 2, 2, 2))
    right = bouquet((1, 1, 1, 5))
    short_degree = 2 * right.count((0, 0))
    assert THETA == F(1, 3)
    # One incoming passage is excluded in each offspring count.
    assert 7 * THETA**2 == F(7, 9) < 1
    assert (short_degree - 1) * THETA == F(5, 3) > 1
    half = F(1, 2)
    assert 1 - (1 - THETA * half) ** (short_degree - 1) > half
    # Root at the hub, three specified surviving short branches, factor 1/2.
    factor = F(1, 5) * (THETA * half)**3 / 2
    assert factor == F(1, 10 * 6**3)
    b0, first = pressure(left)
    other_b0, second = pressure(right)
    assert b0 == other_b0 and abs(first - b0) < 1e-12
    lower = float(factor) * log(Q)
    assert second - first > lower
    print(f"Degree law    exact gap >= log(3/2)/{factor.denominator}, "
          f"numerical pressures {first:.10f} and {second:.10f}")


if __name__ == "__main__":
    main()
