"""Independent exact witness checker. Standard library only. Run with assertions on.

The evidence concerns the saved pair scores, not a claim about their
unrounded real-valued analogues. Each string is an exact binary64 number.
"""
from fractions import Fraction as F
import json
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")


def num(x):
    return F(float.fromhex(x))


def triple(n,col):
    assert 0<=col<n**3
    return col//(n*n),col//n%n,col%n


def feasible(n,cols,masses):
    assert len(cols)==len(masses) and all(w>0 for w in masses)
    used=[[F(0)]*n for _ in range(3)]
    for key,mass in zip(cols,masses):
        for axis,i in enumerate(triple(n,key)):
            used[axis][i]+=mass
    assert all(z==1 for u in used for z in u)


def certificate(n,costs,data,truth):
    if "chosen" in data:
        cols=data["chosen"]
        feasible(n,cols,[1]*n)
        assert cols==sorted(cols)
        assert (data["status"]=="correct")==(cols==truth)
        vw=list(map(num,data["vw"]))
        v,w=vw[:n],vw[n:]
        u=[costs[x]-v[j]-w[k] for x in cols for _,j,k in [triple(n,x)]]
        assert len(u)==n
        # Tight on the proposed integral plan by construction. Strict
        # on every other triple, which proves uniqueness even among LP plans.
        for x,c in enumerate(costs):
            i,j,k=triple(n,x)
            slack=u[i]+v[j]+w[k]-c
            if x in cols:
                assert slack==0
            else:
                assert slack>0
        return data["status"]
    cols=data["columns"]
    masses=[F(x,data["denominator"]) for x in data["numerators"]]
    feasible(n,cols,masses)
    value=sum(costs[x] for x in truth)
    gain=sum(costs[x]*z for x,z in zip(cols,masses))-value
    assert gain>0
    pivot=data["pivot"]
    a=triple(n,pivot)
    tau=F(1,65536)
    # In either branch every integral matching other than truth contains
    # <= n-1 truth triples. Subtract tau on truth columns for the LP bound.
    assert len(data["prices"])==2
    for take,encoded in enumerate(data["prices"]):
        prices=list(map(num,encoded))
        assert len(prices)==3*n
        repair=F(0)
        for x,c in enumerate(costs):
            t=triple(n,x)
            if not take and x==pivot:
                continue
            if take and x!=pivot and any(u==v for u,v in zip(t,a)):
                continue
            i,j,k=t
            lhs=prices[i]+prices[n+j]+prices[2*n+k]
            repair=max(repair,c-(tau if x in truth else 0)-lhs)
        # Adding repair to every first-list price ensures dual feasibility.
        assert sum(prices)+n*repair+(n-1)*tau < value
    return f"feasible fractional score exceeds the unique best integer score by {float(gain):.9g}"


def check(case):
    n=case["n"]
    truth=case["truth"]
    feasible(n,truth,[1]*n)
    s=list(map(num,case["pair_tables"]))
    assert len(s)==3*n*n
    a=num(case["energy"])
    triples=list(product(range(n),repeat=3))
    def build(tables):
        return [tables[i*n+j]+tables[n*n+i*n+k]+tables[2*n*n+j*n+k]
                for i,j,k in triples]
    linear=build(s)
    shaped=build([max(F(0),x/2-a/8,2*x/3-2*a/9) for x in s])
    prices=[None]*(3*n)
    for x in truth:
        i,j,k=triple(n,x)
        ab,ac,bc=s[i*n+j],s[n*n+i*n+k],s[2*n*n+j*n+k]
        prices[i],prices[n+j],prices[2*n+k]=(ab+ac)/2,(ab+bc)/2,(ac+bc)/2
    slack=min(prices[i]+prices[n+j]+prices[2*n+k]-cost
              for (i,j,k),cost in zip(triples,linear))
    assert slack<0
    a1=certificate(n,linear,case["linear"],truth)
    a2=certificate(n,shaped,case["transform"],truth)
    print(f"n={n} b={case['b10']/10:g} rep={case['rep']} | half-edge slack {float(slack):.7g} | linear {a1} | transformed {a2}")


if __name__=="__main__":
    cases=json.loads(Path(__file__).with_name("examples.json").read_text())
    assert len(cases)==3
    for c in cases:
        check(c)
    print("All exact witness checks passed.")
