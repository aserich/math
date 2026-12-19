"""Independent checks of the first moment, second moment and tail comparison.

Count the small designs using integer incidence tables with multiplicities.
A separate recurrence evaluates larger coefficients without enumerating designs.
Use Python 3.12 and keep assertions enabled.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, log, prod, sqrt

def sizes(n,k,d,r):
    m,u=divmod(n*d,k)
    p,v=divmod(n*r,k)
    assert u==v==0
    return m,p

def pattern_counts(n,p):
    return [comb(p,j)*comb(n-p,j) for j in range(min(p,n-p)+1)]

def power(poly,m):
    # A B' = m A' B. Coefficients of B=A^m and A(0)=1.
    b=[1]
    for j in range(1,m*(len(poly)-1)+1):
        num=sum(((m+1)*i-j)*poly[i]*b[j-i] for i in range(1,min(j+1,len(poly))))
        x,y=divmod(num,j)
        assert not y and x>0
        b.append(x)
    assert sum(b)==sum(poly)**m
    return b

def M(n,k,d,r):
    m,p=sizes(n,k,d,r)
    return Q(comb(n,p)*comb(k,r)**m,comb(n*d,p*d))

def W(n,k,d,r):
    m,p=sizes(n,k,d,r)
    cm=comb(k,r)**m
    cn=comb(n,p)
    cd=comb(d*n,d*p)
    a=power(pattern_counts(k,r),m)
    b=pattern_counts(d*n,d*p)
    for j,z in enumerate(pattern_counts(n,p)):
        yield Q(z*cd*a[d*j],cn*cm*b[d*j])

def rows(rem,k):
    if len(rem)==1:
        if k<=rem[0]:yield (k,)
        return
    for x in range(max(0,k-sum(rem[1:])),min(rem[0],k)+1):
        for more in rows(rem[1:],k-x):
            yield (x,)+more

def designs(n,k,d):
    # Specifications in terms of factor rows and ordered sockets.
    def fill(rem,t,prior,w):
        if t==1:
            yield (prior+[rem],w*factorial(k)//prod(map(factorial,rem)))
            return
        for f in rows(rem,k):
            weight=w*factorial(k)//prod(map(factorial,f))
            yield from fill(tuple(x-y for x,y in zip(rem,f)),t-1,prior+[f],weight)
    yield from fill((d,)*n,n*d//k,[],factorial(d)**n)

def exhaust(n,k,d):
    allbits=[(r,list(combinations(range(n),n*r//k))) for r in range(1,k) if n*r%k==0]
    slots=factorial(n*d)
    num=total=0
    first={r:0 for r,_ in allbits}
    pairs={r:[0]*(min(n*r//k,n-n*r//k)+1) for r,_ in allbits}
    for design,w in designs(n,k,d):
        num+=1
        total+=w
        for r,words in allbits:
            sol=[set(a) for a in words if all(sum(row[i] for i in a)==r for row in design)]
            first[r]+=w*len(sol)
            p=n*r//k
            f=[sum(i in a for a in sol) for i in range(n)]
            left=0
            for a in sol:
                for b in sol:
                    j=len(a-b)
                    pairs[r][j]+=w
                    left+=n*n*(p-j)-n*p*p
            assert left==sum((n*x-p*len(sol))**2 for x in f)
    assert total==slots
    for r,_ in allbits:
        mean=M(n,k,d,r)
        assert Q(first[r],slots)==mean
        assert [Q(c,slots)/mean**2 for c in pairs[r]]==list(W(n,k,d,r))
    print('PASS n,k,d',n,k,d,'tables',num,'wirings',total,'occupations',len(allbits),flush=True)
    return num,total,len(allbits)

def limit(k,r,d):
    # Threshold side is determined by exact integers.
    p=r/k
    s=k-r
    assert comb(k,r)**d*(r**r*s**s)**(d-1)>k**(k*(d-1))
    H=-r*log(p)-s*log(1-p)
    print('k,r,d',k,r,d,'threshold %.8f'% (H/(H-log(comb(k,r)))),
        'predicted ratio %.8f'%sqrt((k-1)/(k-d)),flush=True)
    for copies in [4,16,64,256]:
        n=k*copies
        arr=list(W(n,k,d,r))
        u=Q(n*r*s,k*k)
        # Compare the two tails in (9) after the average.
        left=sum((u-j)*w for j,w in enumerate(arr) if j<u)
        right=sum((j-u)*w for j,w in enumerate(arr) if j>u)
        assert left>=right
        print('  %5d %.9f  first tails %.7f %.7f'%(n,float(sum(arr)),left/sqrt(n),right/sqrt(n)),flush=True)

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    totals=[exhaust(*v) for v in [(3,3,2),(4,4,3),(5,5,3),(6,3,2),(6,4,2),
                                (6,6,2),(6,6,3),(7,7,2),(8,8,2),(9,6,2)]]
    print('PASS small tables, wirings, cases',*map(sum,zip(*totals)),flush=True)
    for case in [(6,3,3),(7,3,3),(8,4,4),(9,3,4),(12,5,5),(15,4,5)]:
        limit(*case)
if __name__=='__main__':main()
