"""Cross-check first and last paired trials in every cell using a separate LP.

Recompute the scores directly, construct the incidence matrix by Kronecker
products, enumerate every triple, and use the HiGHS interior-point algorithm.
This is a diagnostic of the implementation, not an independent solver library.
"""
import csv
import json
import math
from pathlib import Path
import sys
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import eye, kron, vstack, csr_matrix

from experiment import cells,SEED


def cases(c,rep):
    n,d=c.n,c.d
    r=math.sqrt(c.b*math.log(n)/d)
    g=np.random.default_rng([SEED,c.design,n,c.b10,rep])
    x=[g.standard_normal((n,d)) for _ in range(3)]
    if c.design!=2:
        z=g.standard_normal((n,d))
        x=[m*math.sqrt(1-r)+z*math.sqrt(r) for m in x]
    order=[g.permutation(n) for _ in range(3)]
    x,y,z=[m[p,:] for m,p in zip(x,order)]
    s=[(x@y.T)*r,(x@z.T)*r,(y@z.T)*r]
    A=d*r**2
    loc=[{int(key):i for i,key in enumerate(p)} for p in order]
    truth=np.array([(i,loc[1][key],loc[2][key]) for i,key in enumerate(order[0])])
    for m in ("linear","transform"):
        scores=s
        if m=="transform":
            scores=[np.maximum.reduce((np.zeros_like(p),(p-A/4)/2,(3*p-A)*2/9)) for p in s]
        costs=np.empty((n,n,n))
        for i in range(n):
            costs[i,:,:]=scores[0][i][:,None]+scores[1][i][None,:]+scores[2]
        yield m,costs.ravel(),np.ravel_multi_index(truth.T,costs.shape)


def incidence(n):
    I=eye(n)
    J=csr_matrix(np.ones((1,n)))
    return vstack([kron(I,kron(J,J)),kron(J,kron(I,J)),kron(J,kron(J,I))],format="csc")


def validate(base,output):
    errors=[]
    mass=[]
    objs=[]
    for c in cells():
        M=incidence(c.n)
        with (base/(c.label+".csv")).open() as f:
            records=list(csv.DictReader(f))
        assert len(records)==c.count
        for rep in (0,c.count-1):
            r=records[rep]
            for method,w,truth in cases(c,rep):
                with warnings.catch_warnings():
                    warnings.filterwarnings("ignore",message="Unrecognized options.*",category=OptimizeWarning)
                    trial=linprog(-w,A_eq=M,b_eq=np.ones(3*c.n),method="highs-ipm",
                                  options={"threads":1,"parallel":False,"time_limit":30.})
                if not trial.success:
                    errors.append((c.label,rep,method,trial.message))
                    continue
                diff=abs(-trial.fun-w[truth].sum()-float(r[method+"_gain"]))
                objs.append(diff)
                if diff>2e-6:
                    errors.append((c.label,rep,method,"objective",diff))
                if r[method+"_certificate"]!="strict":
                    continue
                hit=float(r[method+"_hit_numer"])/int(r[method+"_denom"])
                err=abs(trial.x[truth].sum()-hit)
                mass.append(err)
                if err>1e-5:
                    errors.append((c.label,rep,method,"whole true tuples",err))
    log={"LP_checks":len(objs),"strict_mass_checks":len(mass),
         "max_abs_objective_gain_difference":max(objs),
         "max_abs_true_mass_difference":max(mass),"errors":errors}
    print(json.dumps(log,indent=2))
    (output/"validation.json").write_text(json.dumps(log,indent=2)+"\n")
    if errors:
        raise RuntimeError(errors)


if __name__=="__main__":
    validate(Path(sys.argv[1]),Path(sys.argv[2]))
