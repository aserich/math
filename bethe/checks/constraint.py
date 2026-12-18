"""Section 7.2. Exact unrestricted all-minus trial on the 4-regular tree."""
from fractions import Fraction as F
from math import log


def main():
    q, w, d = F(3, 2), F(6), 4
    c = q - 1
    # At x=0 the coupling is deterministic, so all entropy terms vanish.
    x = F(0)
    assert x < 1 / q
    vertex = c
    normalized_edge = (1 + w / c) / (1 + w)
    assert normalized_edge == F(13, 7)
    unrestricted = vertex * normalized_edge ** (d // 2)
    # exp(P) <= q at zero field from the normalized component product.
    assert unrestricted == F(169, 98) > q
    print(f"Constraint    exp(trial) = {unrestricted} > {q}, "
          f"log gap over log(q) = {log(unrestricted / q):.10f}")


if __name__ == "__main__":
    main()
