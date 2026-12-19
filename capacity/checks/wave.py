#!/usr/bin/env python3
"""Compute the two-user erasure profiles in the paper. Python 3, no dependencies.

The default mode checks the figure data without writing any files. Pass --emit
to print the TeX file on standard output. This is density evolution, not a
simulation of a finite lift or a verification of any Lean statement.
"""
from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from pathlib import Path
import sys

W, L = 16, 144
TIMES = (100, 250, 400, 500)
LAST = 580
ONE, ZERO = D(1), D(0)
DATA = Path(__file__).resolve().parents[1] / "tex" / "wave-data.tex"


def average(x, direction):
    """Cyclic window including the origin and W-1 steps in direction."""
    return [sum((x[(i + direction * j) % L] for j in range(W)), ZERO) / W
            for i in range(L)]


def compute(precision):
    with localcontext() as ctx:
        ctx.prec = precision
        p = v = [ONE] * (L - W) + [ZERO] * W
        out = {}
        for step in range(1, LAST + 1):
            ap = [ONE - e for e in average(p, -1)]
            av = [ONE - e for e in average(v, -1)]
            up = average([ONE - a**15 * b**16 for a, b in zip(ap, av)], 1)
            uv = average([ONE - a**16 * b**15 for a, b in zip(ap, av)], 1)
            pp = [u**47 for u in up[:L-W]] + [ZERO] * W
            vv = [u**15 * (D("0.1") + D("0.9") * u**16) for u in uv[:L-W]] + [ZERO] * W
            for old, new in ((p, pp), (v, vv)):
                if any(not (ZERO <= b <= a <= ONE) for a, b in zip(old, new)):
                    raise ArithmeticError("invalid or nonmonotone erasure profile")
                if new[:L-W] != new[:L-W][::-1]:
                    # The order of summation in reflected windows can differ.
                    if max(abs(x-y) for x, y in zip(new[:L-W], new[:L-W][::-1])) > D("1e-20"):
                        raise ArithmeticError("asymmetric profile")
            p, v = pp, vv
            if step in TIMES or step == LAST:
                out[step] = p[:L-W]
        return out


def render(profiles):
    lines = ["% Produced by checks/wave.py --emit. Private sections 1 through 128."]
    for name, step in zip(("First", "Second", "Third", "Fourth"), TIMES):
        vals = profiles[step]
        lines.append(r"\def\wave" + name + "{% round " + str(step))
        pts = [f"({z},{p:.6f})" for z, p in enumerate(vals, 1)]
        lines.extend("  " + " ".join(pts[i:i+6]) for i in range(0, len(pts), 6))
        lines.append("}")
    return "\n".join(lines) + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the TeX data")
    args = parser.parse_args()
    a, b = compute(44), compute(72)
    text = render(b)
    if render(a) != text:
        raise ArithmeticError("six-decimal coordinates differ across precisions")
    for step in b:
        n = sum(p > D("0.5") for p in b[step])
        if n != sum(p > D("0.5") for p in a[step]):
            raise ArithmeticError("unstable count")
        print(f"Round {step:3d}   sections above 1/2   {n:3d}", file=sys.stderr)
    if args.emit:
        sys.stdout.write(text)
    elif DATA.read_bytes() != text.encode("ascii"):
        raise SystemExit("figure data differ")
    else:
        print("All 512 plotted coordinates match at both precisions.")


if __name__ == "__main__":
    main()
