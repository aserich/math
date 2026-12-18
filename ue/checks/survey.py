"""Exact finite solution counts for a mixture of two UE equations.
No censoring or time limit. Only integer operations in the solver.
"""
from itertools import product
from random import Random
from exhaust import latin,support
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256

def prepare(q,ps):
    # Each key maps the two remaining colors to the missing color in
    # cyclic slot order. This also tests every missing slot.
    T=[]
    for f in ps:
        rows=support(q,f)
        table=[{} for _ in range(3)]
        for z in rows:
            for j in range(3):
                table[j][z[(j+1)%3],z[(j+2)%3]]=z[j]
        assert all(len(h)==q*q for h in table)
        T.append(table)
    return T

def peel(n,edges):
    at=[set() for _ in range(n)]
    for i,(e,_) in enumerate(edges):
        for x in e:at[x].add(i)
    stack=[i for i,a in enumerate(at) if len(a)<=1]
    seen=set()
    free=0
    for _ in range(n):
        if not stack:break
        v=stack.pop()
        assert v not in seen
        seen.add(v)
        if not at[v]:
            free+=1
        else:
            j,=at[v]
            for u in edges[j][0]:
                at[u].remove(j)
                if len(at[u])==1:stack.append(u)
    keep=sorted(set().union(*at))
    assert n-len(seen)-len(keep)+free==n-len(edges)
    return [(edges[i][0],edges[i][1]) for i in keep],free

def solver(n,edges,q,T):
    # Elimination order uses only supports. Compile the deterministic
    # implications and conflict tests once for the full search tree.
    active,free=peel(n,edges)
    left=set(u for e,_ in active for u in e)
    if not left:return q**free
    known=set()
    plan=[]
    while left or active:
        count=Counter()
        step=[]
        for i,(e,t) in enumerate(active):
            absent=[j for j,u in enumerate(e) if u not in known]
            if len(absent)<=1:
                j=absent[0] if absent else 0
                step.append((len(absent),i,j))
            else:
                for j in absent:count[e[j]]+= (n+1 if len(absent)==2 else 1)
        if step:
            a,i,j=min(step)
            e,t=active.pop(i)
            u=e[j]
            plan[-1][1].append((a,u,e[(j+1)%3],e[(j+2)%3],T[t][j]))
            known.add(u)
            left.discard(u)
        else:
            u=max(sorted(left),key=lambda x:count[x])
            plan.append((u,[]))
            known.add(u)
            left.remove(u)
    x=[0]*n
    def walk(h):
        if h==len(plan):return 1
        u,ins=plan[h]
        total=0
        for val in range(q):
            x[u]=val
            for a,i,j,k,m in ins:
                z=m[x[j],x[k]]
                if a:x[i]=z
                elif x[i]!=z:break
            else:total+=walk(h+1)
        return total
    return q**free*walk(0)

def sample(n,m,rng):
    return [(tuple(rng.sample(range(n),3)),rng.randrange(2)) for _ in range(m)]

def main():
    if not __debug__:raise RuntimeError('Use assertions')
    q,ps,name=latin()[0]
    assert all(not all(f(j,j,j) for f in ps) for j in range(q))
    T=prepare(q,ps)
    legacy=Random(142)
    for n in (3,4,5):
        for m in range(n-2,n+3):
            for _ in range(5):
                rows=sample(n,m,legacy)
                z=solver(n,rows,q,T)
                assert z==sum(all(ps[j](*(x[i] for i in e)) for e,j in rows)
                              for x in product(range(q),repeat=n))
    print('Direct comparison with full enumeration passed for 75 instances')
    print(name,'independent fair mixture, each row uses three distinct ordered variables')
    print('seed = 1000000 + 1000*n + m. Columns n m trials sat exact normalized count one, median Z/6^(n-m)')
    run=sha256()
    for n,ms in [(12,[9,10,11,12,13]),(20,[15,17,18,19,20,21]),(30,[23,25,27,28,30,32])]:
        for m in ms:
            rng=Random(1000000+1000*n+m)
            vals=[]
            for j in range(120):
                edges=sample(n,m,rng)
                z=solver(n,edges,q,T)
                run.update(f'{n} {m} {j} {edges} {z}\n'.encode())
                vals.append(z*Q(q)**(m-n))
            vals.sort()
            med=(vals[59]+vals[60])/2
            print(n,m,120,120-vals.count(0),vals.count(1),med,flush=True)
    print('Ordered instance and count SHA-256',run.hexdigest())
if __name__=='__main__':main()

