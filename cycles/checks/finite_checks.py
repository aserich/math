"""Independent finite diagnostics for cycles, 18 December. Python 3.10+, no packages."""
from itertools import combinations, product
from fractions import Fraction as F
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O")

def partition(n, edges, mask):
    parts = list(range(n))
    for i,(x,y) in enumerate(edges):
        if mask >> i & 1:
            a,b = parts[x],parts[y]
            parts = [a if v == b else v for v in parts]
    return [parts.count(v) for v in set(parts)]

def zeta(values, m):
    # Transform by summation over edge subsets.
    a = list(values)
    for j in range(m):
        t = 1 << j
        for i in range(len(a)):
            if i & t:
                a[i] += a[i ^ t]
    return a

configs = inc = pairs = 0
for n in range(1,7):
    edges = list(combinations(range(n),2))
    m = len(edges)
    graphs = range(1 << m)
    sizes = [partition(n,edges,g) for g in graphs]
    configs += len(graphs)
    for k in range(1,n+2):
        val = [sum(max(k-x,0) for x in p) for p in sizes]
        for g in graphs:
            assert 0 <= k*len(sizes[g])-val[g] <= n
            possible = [1<<j for j in range(m) if not g>>j & 1]
            for e in possible:
                assert -k <= val[g|e]-val[g] <= 0
            inc += len(possible)
            for e,f in combinations(possible,2):
                assert val[g|e|f]+val[g] >= val[g|e]+val[g|f]
            pairs += len(possible)*(len(possible)-1)//2
    for q in (2,3):
        masks = [sum((x[u]==x[v])<<j for j,(u,v) in enumerate(edges))
                 for x in product(range(q),repeat=n)]
        # w=1, integer q. Direct spin count vs. FK sum on each simple graph.
        fk = zeta((q**len(p) for p in sizes),m)
        for g in graphs:
            assert fk[g] == sum(1<<(g & mask).bit_count() for mask in masks)
    for q,w in product((F(3,2),F(2),F(3)),(F(0),F(1,3),F(2))):
        fk = zeta((q**len(sizes[g])*w**g.bit_count() for g in graphs),m)
        for g in graphs:
            if g.bit_count() == n-len(sizes[g]):
                assert fk[g] == q**n*(1+w/q)**g.bit_count()
        if n>=3:
            cycle = sum(1<<j for j,(a,b) in enumerate(edges) if b-a in (1,n-1))
            assert fk[cycle] == (q+w)**n+(q-1)*w**n
            if q==2:
                # exp(2 beta)=1+w, hence e^(beta*m) times the Ising sum
                assert fk[cycle] == sum((1+w)**sum(x[i]==x[i-1] for i in range(n))
                                       for x in product((-1,1),repeat=n))
    print(n,len(graphs),'graphs passed')
print(configs,'graphs;',inc,'increments;',pairs,'mixed second differences')
# Adjacent entropy differences in the common-quantile sorting step.
rows = [(8,a,b,c,0) for a,b,c in product(range(9),repeat=3) if a>=b>=c]
def key(row):
    # H = log 8 - log(key)/8
    return prod((a-b)**(a-b) for a,b in zip(row,row[1:]))
for a,b in combinations(rows,2):
    assert key(tuple(map(min,a,b)))*key(tuple(map(max,a,b))) <= key(a)*key(b)
print(len(rows)*(len(rows)-1)//2,'entropy pairs passed')
k=1
j=0
for s in range(1,1000001):
    if (k+1)**3<=s: k+=1
    # j=floor(2*s^(2/3)/3), without rounding error
    while (3*(j+1))**3<=8*s*s: j+=1
    M=1+j
    assert (2*k+1)*(M-1)<=2*s+1 and (2*k)**3>=s and (3*M)**3>8*s*s
print('scale constraints and constant through 1,000,000 passed')
# 2 h(1/10) < h(9/20) certified without logarithms.
def exp20h(t):
    return F(20**20,t**t*(20-t)**(20-t))
assert exp20h(2)**2 < exp20h(9)
print('soft antiferromagnetic example entropy bound passed')
