"""Paired exact GF(2) feasibility on the two- and three-form models.

Standard library. One u,v pair per ring input and a right-side bit.
The two supports share the i.i.d. uniform positions and fair RHS. At each
position an independent uniform integer modulo 6 supplies the two maps by
reduction modulo 2 or 3. Densities use nested prefixes within each instance.
"""
import hashlib
import random
from collections import Counter
from itertools import product
from struct import pack

SPOTS=(1750,1800,1836,1875,1900,1926,1950,1975,2000)
SEED=671293
BATCHES=((128,400),(512,200),(2048,80))
digest=hashlib.sha256()


class Rank:
    def __init__(self,n):
        self.basis = [0]*(2*n+1)
        self.deficit = 0
        self.sat=True

    def insert(self,w):
        while w>1:
            j=w.bit_length()-1
            e=self.basis[j]
            if not e:
                self.basis[j]=w
                return
            w^=e
        self.deficit+=1
        self.sat &= w==0


def instance(n,stops,rng,check=False):
    two,three=Rank(n),Rank(n)
    points=range(n)
    if check:
        active=[list(range(1,1<<(2*n+1),2)) for _ in range(2)]
    for m in range(1,max(stops)+1):
        i,j,k=rng.sample(points,3)
        a,b,c=rng.randrange(6),rng.randrange(6),rng.randrange(6)
        y=rng.getrandbits(1)
        digest.update(pack("<III4B",i,j,k,a,b,c,y))
        for l,(q,R) in enumerate(((2,two),(3,three))):
            w=y|((1+a%q)<<(1+2*i))|((1+b%q)<<(1+2*j))|((1+c%q)<<(1+2*k))
            R.insert(w)
            if check:
                active[l]=[x for x in active[l] if (w & x).bit_count()%2==0]
                assert len(active[l])==((1<<(2*n-m+R.deficit)) if R.sat else 0)
        if m in stops:
            yield (m,two.deficit,three.deficit,int(two.sat),int(three.sat))


def main():
    test=random.Random(87612)
    for _ in range(200):
        list(instance(5,(12,),test,True))
    print("PASS 4800 prefix counts against complete enumeration.")
    print("Same support and RHS for both. Digits 10 and 01 indicate which single system is satisfiable.")
    print("n trials label m 2_full 3_full 2_sat 3_sat both 10 01 neither sum_2_def sum_3_def")
    rng=random.Random(SEED)
    for n,runs in BATCHES:
        stops={(s*n+500)//1000:s for s in SPOTS}
        assert len(stops)==len(SPOTS)
        data=Counter()
        for _ in range(runs):
            for m,d,e,a,b in instance(n,stops,rng):
                data[m,'2']+=d==0
                data[m,'3']+=e==0
                data[m,a,b]+=1
                data[m,'d']+=d
                data[m,'e']+=e
                digest.update(pack("<III2B",m,d,e,a,b))
        for m,label in stops.items():
            A,B,C,D=(data[m,a,b] for a,b in product((1,0),repeat=2))
            assert A+B+C+D==runs
            assert A+B>=data[m,'2'] and A+C>=data[m,'3']
            print(n,runs,label,m,data[m,'2'],data[m,'3'],A+B,A+C,A,B,C,D,data[m,'d'],data[m,'e'])
    print("SHA-256 of generated rows and observations",digest.hexdigest())


if __name__=='__main__':
    main()
