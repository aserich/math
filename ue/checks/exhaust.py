"""Finite record fibers, type counts, weights and moments. No floats, no dependencies."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product,permutations
from math import factorial,prod

def latin():
    perm=list(permutations(range(3)))
    def multiply(x,y):
        return perm.index(tuple(perm[x][i] for i in perm[y]))
    assert any(multiply(i,j)!=multiply(j,i) for i,j in product(range(6),repeat=2))
    S3=lambda x,y,z:multiply(multiply(x,y),z)==1
    C6=lambda x,y,z:(x+y+z)%6==4
    xor=lambda x,y,z:x^y^z==0
    xnor=lambda x,y,z:x^y^z==1
    def pair(p):
        return lambda *v:p(*(i%2 for i in v)) and p(*(i//2 for i in v))
    return [(6,(S3,C6),'S3 and C6'),(2,(xor,xnor),'binary'),
            (4,(pair(xor),pair(xnor)),'binary pairs')]

def support(q,psi):
    a=tuple(v for v in product(range(q),repeat=3) if psi(*v))
    assert len(a)==q*q
    for j in range(3):
        assert len({v[:j]+v[j+1:] for v in a})==len(a)
    return a

def record(w,T,var):
    # Prices scaled by 8. Each round has capacity 3/4 and step 1/2.
    p=[0]*(max(var)+1)
    r=[[] for _ in var]
    for _ in range(T):
        wins=[0]*len(p)
        for e in range(0,len(var),3):
            who=min(range(e,e+3),key=lambda j:p[var[w[j]]])
            wins[var[w[who]]]+=1
            for j in range(e,e+3):
                r[j].append((p[var[w[j]]],int(j==who)))
        p=[min(8,max(0,y+4*x-3)) for y,x in zip(p,wins)]
    slot=tuple(tuple(x) for x in r)
    sock=[None]*len(var)
    for j,k in enumerate(w):sock[k]=slot[j]
    return slot,tuple(sock)

def onecase(q,ps,name,T,var):
    n=max(var)+1
    m=len(ps)
    sets=[support(q,f) for f in ps]
    clauses=[sum(v,()) for v in product(*sets)]
    labels=list(product(range(q),repeat=n))
    socketlist=[(tuple(x[i] for i in var), tuple(sorted(x))) for x in labels]
    # Independent enumeration of solutions by predicate masks for each edge.
    @lru_cache(None)
    def mask(e,u):
        return sum(1<<a for a,x in enumerate(labels) if ps[e](*(x[j] for j in u)))
    fibers=defaultdict(list)
    distribution=Counter()
    indexed=[]
    first={}
    for w in permutations(range(len(var))):
        u=tuple(var[i] for i in w)
        z=mask(0,u[:3])&mask(1,u[3:6])
        if m==3:z&=mask(2,u[6:])
        z=z.bit_count()
        if T==1:
            rec=tuple(sorted(w[::3]))
            if rec not in first:first[rec]=record(w,T,var)
            fibers[first[rec]].append(z)
        else:fibers[record(w,T,var)].append(z)
        indexed.append(z)
        distribution[z]+=1
    profiles=0
    different=0
    @lru_cache(None)
    def profile(index,variables):
        def key(x):
            return tuple(tuple(sorted(x[i] for i in indices)) for indices in index)
        if variables:return Counter((key(x),h) for x,h in socketlist)
        return Counter(key(x) for x in clauses)
    @lru_cache(None)
    def cost(x):
        return prod(m**m for m in Counter(x).values())
    @lru_cache(None)
    def ways(x):
        return prod(factorial(m) for m in Counter(x).values())
    def groups(codes,order):
        return tuple(tuple(i for i,r in enumerate(codes) if r==code) for code in order)
    for (slots,sockets),zs in fibers.items():
        order=sorted(set(slots))
        left,right=groups(sockets,order),groups(slots,order)
        sizes=tuple(map(len,left))
        assert sizes==tuple(map(len,right))
        assert len(zs)==prod(factorial(n) for n in sizes)
        pA=profile(left,True)
        pB=profile(right,False)
        tot=0
        loads=[sum(y for s,r in enumerate(sockets) if var[s]==i for _,y in r)
               for i in range(n)]
        assert sum(loads)==m*T
        extra=sum(max(0,4*l-3*T) for l in loads)
        # Exact exponentiation by 4T of the entropy inequality before
        # applying the polynomial multinomial estimate.
        power=(3*n-4*m)*T+extra
        assert power>=0
        rhs=q**power*n**(n*T)*prod(i**i for i in sizes)**(4*T)
        for (u,h),a in pA.items():
            b=pB[u]
            if not b:continue
            assert (a*b*prod(cost(x) for x in u))**(4*T)*cost(h)**T<=rhs
            profiles+=1
            tot+=a*b*prod(ways(x) for x in u)
        assert tot==sum(zs)
        different+=int(len(set(zs))>1)
    print(name,''.join(str(i) for i in var),'rounds',T,'wirings',len(indexed),'record fibers',len(fibers),
          'fibers with varying Z',different,'nonempty profiles',profiles)
    print('  Z -> frequency',sorted(distribution.items()))
    return indexed

def main():
    if not __debug__:raise RuntimeError('Use assertions')
    for T in (1,3,7):
        var=(0,0,1,1,2,3)
        answers=[onecase(q,ps,name,T,var) for q,ps,name in latin()]
        assert [x*x for x in answers[1]]==answers[2]
        onecase(*latin()[0],T,(0,0,1,1,2,2))
    var=(0,0,0,1,1,2,2,3,3)
    binary=[]
    for q,ps,name in latin()[1:]:
        binary.append(onecase(q,ps+ps[:1],name,1,var))
    assert [x*x for x in binary[0]]==binary[1]
    print('PASS exact record fibers, conditional products, entropy bounds and paired counts')

if __name__=='__main__':main()

