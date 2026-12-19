"""Independent primal and character computations for the tree-size exponent.

Prime fields. Marks are r by g matrices over the chosen field, listed as
tuples of output columns. The DP works for cyclic coordinate powers Z/q
as well. The mark distribution affects the exponent only through its support.
"""
from itertools import product, combinations_with_replacement
from functools import lru_cache
from random import Random
from fractions import Fraction

def vec(q,n):
    return tuple(product(range(q),repeat=n))


def add(q,x,y):
    return tuple((i+j)%q for i,j in zip(x,y,strict=True))


def sub(q,x,y):
    return tuple((i-j)%q for i,j in zip(x,y,strict=True))


def dot(q,a,b):
    return sum(i*j for i,j in zip(a,b,strict=True))%q


def mul(q,M,x):
    return tuple(dot(q,r,x) for r in zip(*M,strict=True))


def dual(q,M,y):
    return tuple(dot(q,c,y) for c in M)


def relax(cost,s,v):
    if s not in cost or v<cost[s]:
        cost[s]=v


def plus(A,B,merge):
    cost={}
    for a,x in A.items():
        for b,y in B.items():
            relax(cost,merge(a,b),x+y)
    return cost


def character(q,P,Q,k):
    g,r=len(P[0]),len(P[0][0])
    zero=(0,)*g
    records=[(tuple(set(dual(q,M,y) for M in P)),{dot(q,b,y) for b in Q}) for y in vec(q,r)]
    d={(zero,0):0}
    for t in range(1,q**(g+1)+1):
        c=plus(d,d,lambda x,y:(add(q,x[0],y[0]),(x[1]+y[1])%q))
        for shifts,values in records:
            child={}
            for a in shifts:
                b=sub(q,zero,a)
                for u in range(q):
                    if (b,u) in d:
                        relax(child,u,d[b,u])
            if not child:continue
            partial={v:1 for v in values}
            for _ in range(k-1):
                partial=plus(partial,child,lambda x,y:(x+y)%q)
            for a in shifts:
                for w,cost in partial.items():relax(c,(a,w),cost)
        assert all(c[s]<=v for s,v in d.items())
        if c==d:break
        d=c
    return min((v for (z,t),v in d.items() if z==zero and t),default=None)


def primal(q,P,Q,k):
    g,r=len(P[0]),len(P[0][0])
    full=frozenset(vec(q,g))
    maps=[{x:mul(q,M,x) for x in full} for M in P]
    zero=(0,)*r
    @lru_cache(None)
    def sum_sets(A,B):
        return frozenset(add(q,x,y) for x in A for y in B)
    d={full:0}
    while True:
        c=plus(d,d,lambda x,y:x&y)
        terms={}
        for S,cost in d.items():
            for M in maps:relax(terms,frozenset(M[x] for x in S),cost)
        out={frozenset({zero}):1}
        for _ in range(k-1):
            out=plus(out,terms,sum_sets)
        for M in maps:
            for b in Q:
                for total,cost in out.items():
                    relax(c,frozenset(x for x in full if sub(q,b,M[x]) in total),cost)
        if c==d:break
        d=c
    return d.get(frozenset())


def family(r):
    """Degree-one to degree-two map of the r-generator ring."""
    return [tuple(tuple(int(h==(i if i==j else r)) for h in range(r+1))
            for j in range(r)) for i in range(r)]


def star():
    """Enumerate the two shield rows at one shared variable in Example 4.10.

    List positions for each shield are the shared variable, then the two
    leaves. Quadratic target W on all rows. Exhaustive over 3^7 labeled cases.
    """
    q,r=2,3
    p=family(r)
    target=(0,0,0,1)
    V=vec(q,r)
    m=[[mul(q,M,x) for x in V] for M in p]
    possible={}
    for h,i,j in product(range(r),repeat=3):
        leaf={add(q,x,y) for x in m[i] for y in m[j]}
        possible[h,i,j]={x for x,y in enumerate(m[h]) if sub(q,target,y) in leaf}
    count=0
    for i,A,B in product(range(r),possible,possible):
        found={m[i][x] for x in possible[A]&possible[B]}
        assert (0,0,0,0) in found
        trap=target not in found
        pred=(len({i,A[0],B[0]})==3 and A[0] not in A[1:] and B[0] not in B[1:])
        assert trap==pred
        count+=trap
    assert count==96
    C=Fraction(3**6)*Fraction(count,2*3**7)**3
    print("Example 4.10   traps",count,"of",3**7,"ordered local cases. Coefficient for p=1:",C)
    assert C==Fraction(4096,531441)


def main():
    assert __debug__
    kcount=0
    print("q r k   dual  primal   exponent")
    for q,r in [(2,3),(3,3),(2,4),(3,4),(2,5)]:
        P=family(r)
        Q=[(0,)*r+(1,)]
        for k in (3,4,6):
            n=character(q,P,Q,k)
            assert n==1+(r-1)*k
            checked=(q**r<=32)
            if checked:assert primal(q,P,Q,k)==n
            print(q,r,k,n,n if checked else "-",Fraction(n-1,n))
            kcount+=1
    star()
    rng=Random(132537)
    summary={}
    for _ in range(300):
        q=rng.choice((2,3,4))
        g=rng.choice((1,2))
        V=vec(q,2)
        P=[tuple(rng.choice(V) for _ in range(g)) for M in range(rng.randrange(1,5))]
        if rng.random()<0.5:
            # Give every map a common output bit/group.
            P=[tuple((rng.randrange(1,q),0) for _ in range(g)) for m in P]
            Q=[(1,0)]
        else:
            Q=[rng.choice(V) for b in range(rng.randrange(1,3))]
        k=rng.randrange(3,6)
        a,b=primal(q,P,Q,k),character(q,P,Q,k)
        assert a==b,(q,P,Q,k,a,b)
        summary[str(a)]=summary.get(str(a),0)+1
    print("Random paired calculations",sorted(summary.items()))
    # Include all unit and nonunit pairs in short cyclic examples.
    passed=0
    for q in range(2,11):
        for i,j in combinations_with_replacement(range(1,q),2):
            P=[((i,),),((j,),)]
            for b in range(1,q):
                Q=[(b,)]
                for k in [3,4]:
                    assert primal(q,P,Q,k)==character(q,P,Q,k)
                    passed+=1
    print("Cyclic pairs checked",passed)
    print("PASS. All tree-size comparisons agree.")


if __name__=="__main__":
    main()
