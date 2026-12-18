"""Reproduce the two polylines in section 8.6 from rational values of f."""
from fractions import Fraction as F
from pathlib import Path
import sys

def value(epsilon, x):
    u = 1 - x
    y = 1 - u**4
    return epsilon*y**3 - F(3,5)*(1-u**5-5*x*u**4)

low, high = F(128,225), F(3,5)
half = F(1,2)
assert low*(1-half**4)**2 == half
assert value(low, half) == -F(3,160)
assert value(high, half) == F(141,20480)
assert low*2*(1-half**4)*4*half**3 == F(8,15)

lines = []
for eps, style in [(low, 'black,dashed'), (high, 'ink')]:
    lines.append(r'\draw[thick,'+style+'] plot coordinates {')
    for i in range(201):
        x = F(i,200)
        lines.append(f'  ({float(x):.3f},{float(100*value(eps,x)):.9f})')
    lines.append('};')
data = '\n'.join(lines)+'\n'
path = Path(__file__).resolve().parents[1]/'tex'/'curves.tex'
if sys.argv[1:] == ['--write']:
    path.write_text(data)
assert path.read_text()==data
print("Section 8.6: 402 plot coordinates checked; midpoint values -3/160, 141/20480.")
