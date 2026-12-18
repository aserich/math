"""Reproducible (3,5) BEC illustration. Sampling error has no proof role."""

from random import Random
from statistics import mean, stdev
from math import sqrt


def residual(bits, epsilon, rng):
    # Every check has five socket slots. Multiplicities cancel modulo two.
    erased = [rng.random() < epsilon for _ in range(bits)]
    slots = list(range(bits)) * 3
    rng.shuffle(slots)
    pivots = {}
    for i in range(0, len(slots), 5):
        row = 0
        for bit in slots[i : i + 5]:
            if erased[bit]:
                row ^= 1 << bit
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    nullity = sum(erased) - len(pivots)
    assert 0 <= nullity <= sum(erased)
    return nullity / bits


def trial(e):
    def f(x):
        y = 1 - (1 - x) ** 4
        return e * y**3 - 3 * (1 - (1 - x) ** 5 - 5 * x * (1 - x) ** 4) / 5

    return max(f(i / 20000) for i in range(20001))


rng = Random(20074557357)
print("Bits   BEC    mean nullity/bit   std error    scalar max (grid)")
for e in (0.55, 0.59, 0.63, 0.75, 1.0):
    limit = trial(e)
    for bits in (500, 2000):
        runs = [residual(bits, e, rng) for _ in range(48)]
        print(
            f"{bits:4d}   {e:.2f}   {mean(runs):12.6f}    {stdev(runs) / sqrt(len(runs)):10.6f}    {limit:12.6f}"
        )
