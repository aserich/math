"""Noiseless bipartite parity checks, GF(2), 3-regular by uniform matching."""
from itertools import permutations
from random import Random
from fractions import Fraction as Q

def bits(n,perm):
    # Conditional entropy in bits is the number of connected components.
    P=[*range(2*n)]
    def root(i):
        while i!=P[i]:
            P[i]=P[P[i]]
            i=P[i]
        return i
    for j,u in enumerate(perm):
        P[root(j//3)]=root(n+u//3)
    return len(set(map(root,range(2*n))))
def trial(p,r):
    # fraction of free messages on left and right. Site minus check loss.
    return (p**3+r**3-3*p*r)/2
def main():
    assert __debug__
    assert trial(Q(1),Q(0))==Q(1,2) and trial(Q(0),Q(0))==0 and trial(Q(1),Q(1))<0
    seed=144140
    print('Unrestricted 1/2, fixed maximum 0, seed',seed)
    rng=Random(seed)
    print('Vertices  samples  E components   E bits/vertex')
    for n in [1,2,3,4,8,16,32,64,128,256,512,1024,2048]:
        v=list(range(3*n))
        if n<=3:
            samples=[bits(n,perm) for perm in permutations(v)]
        else:
            samples=[]
            for _ in range(256):
                rng.shuffle(v)
                samples.append(bits(n,v))
        print(2*n,len(samples),round(sum(samples)/len(samples),7),
              round(sum(samples)/len(samples)/(2*n),9),flush=True)
if __name__=='__main__':main()

