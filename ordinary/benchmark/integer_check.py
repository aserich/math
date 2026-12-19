"""Secondary diagnostic. Solve the integer linear objective on fractional cases.

Hidden orders are inaccessible to integer_optimum. Conservative bounds on
the rounded pair tables verify exact uniqueness for the supplied floats.
"""
import argparse
from collections import Counter
from pathlib import Path
import time
import numpy as np
from scipy.optimize import linear_sum_assignment
import analyze
import experiment as ex
import solver as lp


def unit_sum(arr,indices):
    return sum(int(x) for x in arr[indices])


def improve(s):
    """Starting feasible matchings from pair scores and coordinate ascent."""
    n=s.shape[1]
    p,q,r=s
    ij=linear_sum_assignment(p,maximize=True)[1]
    ik=linear_sum_assignment(q,maximize=True)[1]
    jk=linear_sum_assignment(r,maximize=True)[1]
    keys=np.arange(n)
    for startj,startk in ((ij,ik),(ij,jk[ij]),(jk.argsort()[ik],ik)):
        j,k=startj,startk
        yield ex.encode(np.stack([j,k],axis=1))
        for _ in range(8):
            oldj,oldk=j,k
            j=linear_sum_assignment(p+r[:,k].T,maximize=True)[1]
            k=linear_sum_assignment(q+r[j,:],maximize=True)[1]
            # A reassignment of the anchor given the paired other two views.
            mapping=linear_sum_assignment(p[:,j]+q[:,k],maximize=True)[1]
            j,k=j[mapping],k[mapping]
            if np.array_equal(oldj,j) and np.array_equal(oldk,k):
                break
            assert np.array_equal(np.sort(j),keys) and np.array_equal(np.sort(k),keys)
            yield ex.encode(np.stack([j,k],axis=1))


def upper_bound(v,cq,allowed):
    """Valid upper bound for every integral plan using only allowed columns."""
    p=72*lp._units(v)
    residual=lp.slacks(p,cq)
    short=max(0,lp.ERROR-int(residual[allowed].min()))
    # Adding short to each of the first n row prices repairs all inequalities.
    return sum(map(int,p))+short*(len(v)//3)


def integer_optimum(s,limit=1000):
    n=s.shape[1]
    c=lp.triples(s)
    cq=lp.triples(lp.integer_tables(s,0,True))
    # The incumbent always consists of n disjoint triples. No hidden labels.
    best=max(improve(s),key=lambda x:unit_sum(cq,x))
    lower=unit_sum(cq,best)-n*lp.ERROR
    verts=lp.vertices(n)
    choices=[np.ones(n**3,dtype=bool)]
    solves=0
    smallest=None
    while choices:
        allowed=choices.pop()
        if not allowed.any():
            continue
        if solves>=limit:
            raise RuntimeError("Search limit reached")
        for e in (-16,-21,-26,-31):
            # Decrease each incumbent column by tau. Every *other* matching
            # uses at most n-1 such columns. The dual must beat that bound.
            tau=2.**e
            tau_q=int(lp.UNITS*tau)
            w=c.copy()
            w[best]-=tau
            w[~allowed]=-300.
            work=cq.copy()
            work[best]-=tau_q
            ans=lp.optimize(w,n,lp.pool(w,n,12 if n>8 else 0))
            solves+=1
            upper=upper_bound(ans.prices,work,allowed)+(n-1)*tau_q
            if upper < lower:
                margin=lower-upper
                smallest=margin if smallest is None else min(smallest,margin)
                break
            if not allowed[ans.cols].all():
                raise ArithmeticError("Artificial column in open branch")
            if len(ans.cols)==n:
                q=lp.rational(n,ans)
                assert q.integral
                newlower=unit_sum(cq,q.cols)-n*lp.ERROR
                if newlower>lower+2*n*lp.ERROR:
                    best=q.cols
                    lower=newlower
                    choices.append(allowed)
                    break
                continue
            # Split the search into all matchings omitting this triple and
            # all those using it. These choices exhaust integer feasibility.
            col=ans.cols[np.argmin(np.abs(ans.amounts-.5))]
            assert allowed[col]
            forbid=allowed.copy()
            forbid[col]=False
            require=allowed & ~np.any(verts==verts[col],axis=1)
            require[col]=True
            choices.extend([forbid,require])
            break
        else:
            raise ArithmeticError("Could not certify distinct matching")
    assert smallest is not None and smallest>0
    return best,solves,smallest/lp.UNITS


def worker(base,out):
    details=[]
    groups=Counter()
    start=time.perf_counter()
    for cell in ex.cells():
        if cell.design==2:
            continue
        rows=analyze.read(cell,base)
        for row in rows:
            if row["linear_status"] in ("correct","wrong"):
                assert row["linear_certificate"]=="strict" and row["linear_integral"]=="1"
                continue
            assert row["linear_status"]=="fractional"
            rep=int(row["rep"])
            obs,truth=ex.draw(cell,rep)
            s=ex.pairs(obs,cell.rho)
            keys,nodes,margin=integer_optimum(s)
            # Only now read the correspondence.
            anchor=ex.encode(truth)
            integer_ok=np.array_equal(keys,anchor)
            w=lp.triples(s)
            advantage=float(w[keys].sum()-w[anchor].sum())
            lp_gain=float(row["linear_gain"])
            assert -1e-8<=advantage<=lp_gain+1e-7
            assert abs(advantage)<1e-8 if integer_ok else advantage>0
            typ=ex.DESIGNS[cell.design][0]
            groups[(typ,cell.n,cell.b,integer_ok)]+=1
            details.append(dict(group=typ,n=cell.n,b=cell.b,rep=rep,
                lp_over_truth=lp_gain,integer_over_truth=advantage,
                lp_over_integer=lp_gain-advantage,integer_exact=int(integer_ok),
                transform_exact=int(row["transform_status"]=="correct"),
                bound_margin=margin,lp_calls=nodes))
    out.mkdir(exist_ok=True,parents=True)
    analyze.savecsv(out/"integer.csv",details)
    print("Fractional LP cases",len(details), "restored by integer optimum",
          sum(d["integer_exact"] for d in details))
    print("By design",groups)
    print("Seconds",round(time.perf_counter()-start,3))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("base",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    worker(args.base,args.output)
