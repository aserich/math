"""Regenerate the illustrative witnesses from the frozen seed table."""
import json
from pathlib import Path
import numpy as np
import experiment as ex
import solver as lp
import analyze


def flathex(a):
    return [float(x).hex() for x in a.ravel()]


def integral_support(fit,c):
    p=fit.plan
    n=len(p.cols)
    assert p.integral
    w=c.copy()
    w[p.cols]-=2.**-16
    opt=lp.optimize(w,n,np.arange(n**3))
    return dict(chosen=p.cols.tolist(),vw=flathex(opt.prices[n:]))


def split_proof(fit,c,incumbent):
    """Cover all integer matchings by two LP upper bounds, at one branching column."""
    p=fit.plan
    n=len(incumbent)
    assert not p.integral
    pivot=int(p.cols[np.argmin(np.abs(p.numer/p.denom-.5))])
    verts=lp.vertices(n)
    both=[]
    for take in [False,True]:
        allowed=np.ones(n**3,dtype=bool)
        if take:
            allowed[np.any(verts==verts[pivot],axis=1)]=False
            allowed[pivot]=True
        else:
            allowed[pivot]=False
        w=c.copy()
        w[incumbent]-=2.**-16
        w[~allowed]=-300.
        opt=lp.optimize(w,n,np.arange(n**3))
        both.append(flathex(opt.prices))
    return dict(pivot=pivot,prices=both,columns=p.cols.tolist(),
                numerators=p.numer.tolist(),denominator=p.denom)


def make(cell,rep):
    r=analyze.read(cell,Path("results"))[rep]
    data,errors,s,a,fits,t=ex.trial(cell,rep,retain=True)
    assert not errors
    out=dict(n=cell.n,d=cell.d,b10=cell.b10,rep=rep,truth=ex.encode(t).tolist(),
             energy=a.hex(),pair_tables=flathex(s))
    for m,fit in fits.items():
        c=lp.triples(s if m=="linear" else lp.score(s,a))
        status=data[m+"_status"]
        assert status==r[m+"_status"]
        out[m]=(integral_support(fit,c) if fit.plan.integral else
                split_proof(fit,c,ex.encode(t)))
        out[m]["status"]=status
    return out


if __name__=="__main__":
    # First discordances of each sign with negative half-edge slack, plus a
    # case with an integrality gap uncovered by the secondary diagnosis.
    cases=[make(ex.Cell(1,8,25),rep) for rep in (39,336)]
    cases.append(make(ex.Cell(1,16,22),1000))
    Path("examples.json").write_text(json.dumps(cases,indent=2)+"\n")
