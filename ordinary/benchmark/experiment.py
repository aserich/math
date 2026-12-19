"""Instances, comparators, and blinded evaluation for the Gaussian study."""
from dataclasses import dataclass
from itertools import combinations
from math import log, log1p, sqrt, ceil
from time import perf_counter_ns
import traceback

import numpy as np
from scipy.optimize import linear_sum_assignment
import solver as lp

SEED = 202612140508
NS = (8,16,32)
TENTHS = (16,22,25,28,34)
DESIGNS = {1: ("main",2000), 2: ("null",200), 3: ("example",1000)}
PAIRS = tuple(combinations(range(3),2))
METHODS = ("linear","transform")


@dataclass(frozen=True)
class Cell:
    design: int
    n: int
    b10: int

    @property
    def label(self):
        return f"{DESIGNS[self.design][0]}_{self.n:02d}_{self.b10}"

    @property
    def count(self):
        return DESIGNS[self.design][1]

    @property
    def d(self):
        return self.n if self.design == 3 else ceil(128*log(self.n)**3)

    @property
    def b(self):
        return self.b10 / 10

    @property
    def rho(self):
        return sqrt(self.b*log(self.n)/self.d)

    @property
    def cut(self):
        r = self.rho
        return 0. if self.design == 2 else -self.d/2 * log1p(-2*r*r/(1+r))/log(self.n)


def cells():
    return [Cell(kind,n,b) for n in NS for kind in DESIGNS
            for b in (TENTHS if kind != 3 else (25,))]


def draw(cell, rep, key=SEED):
    """Truth is the last return value and never supplied to the methods."""
    n, d, r = cell.n, cell.d, cell.rho
    seed = np.random.SeedSequence([key,cell.design,n,cell.b10,rep])
    rng = np.random.Generator(np.random.PCG64(seed))
    obs = rng.standard_normal((3,n,d))
    if cell.design != 2:
        obs *= sqrt(1-r)
        obs += sqrt(r)*rng.standard_normal((n,d))
    order = np.stack([rng.permutation(n) for _ in range(3)])
    for v in range(3):
        obs[v] = obs[v,order[v]]
    truth = np.stack([order[v].argsort()[order[0]] for v in (1,2)],axis=1)
    return obs, truth


def pairs(obs,r):
    return np.stack([r*(obs[a] @ obs[b].T) for a,b in PAIRS])


def hungarian(s):
    """Two separate optimal bipartite assignments from anchor list 0."""
    return np.column_stack([linear_sum_assignment(p,maximize=True)[1] for p in s[:2]])


def ratios(s, norms, rho, d):
    """Log-likelihood ratios for a pair and for a triple versus singletons."""
    u = rho*rho
    lr2 = np.stack([(-d/2)*log1p(-u) + (t-(u/2)*(norms[x,:,None]+norms[y,None,:]))/(1-u)
                    for (x,y),t in zip(PAIRS,s)])
    c3 = (-d/2)*(2*log1p(-rho)+log1p(2*rho))
    coeff = (1-rho)*(1+2*rho)
    return lr2, c3, coeff


def layered(s,norms,rho,d,b):
    """Theorem 17 with m=K=3, Appendix G.1, midpoint alpha, index-order scan."""
    n = s.shape[1]
    alpha_log = (2/3+b/2)*.5*log(n)
    lr2, c3, coeff = ratios(s,norms,rho,d)
    cap = ceil(n**(1/3))
    while (cap-1)**3 >= n:
        cap -= 1
    while cap**3 < n:
        cap += 1
    u, v = lr2[0] > alpha_log, lr2[1] > alpha_log
    keep = (u.sum(axis=1)<=cap) & (v.sum(axis=1)<=cap)
    if np.sum(u[keep]) > 2*n**(4/3):
        return np.repeat(np.arange(n)[:,None],2,axis=1), 0, True
    # Enumerate the same prefix extensions in index order. For these
    # small inputs a dense Boolean array is convenient for the join.
    i,j,k = np.nonzero((keep[:,None] & u)[:,:,None] & v[:,None,:])
    lr3 = c3 + (s[0,i,j]+s[1,i,k]+s[2,j,k] -
                rho*rho*(norms[0,i]+norms[1,j]+norms[2,k]))/coeff
    good = ((lr3 > 3*alpha_log) & (lr3-lr2[0,i,j] > 2*alpha_log) &
            (lr3-lr2[1,i,k] > 2*alpha_log) & (lr3-lr2[2,j,k] > 2*alpha_log))
    unused = np.ones((3,n),bool)
    out = np.empty((n,2),int)
    for a,y,z in zip(i[good],j[good],k[good]):
        if unused[0,a] and unused[1,y] and unused[2,z]:
            unused[0,a] = unused[1,y] = unused[2,z] = False
            out[a] = y,z
    for j in (1,2):
        out[unused[0],j-1] = np.flatnonzero(unused[j])
    return out, int(n-unused[0].sum()), False


def encode(truth):
    n = len(truth)
    return (np.arange(n)*n + truth[:,0])*n + truth[:,1]


def half_edge(s,truth):
    """Post-hoc diagnostic for the linear LP only. Returns min off-truth slack."""
    n=len(truth)
    i,j,k = np.arange(n),truth[:,0],truth[:,1]
    ab,ac,bc = s[0,i,j],s[1,i,k],s[2,j,k]
    u = np.empty((3,n))
    u[0,i],u[1,j],u[2,k] = .5*(ab+ac),.5*(ab+bc),.5*(ac+bc)
    off = lp.slacks(u,lp.triples(s))
    off[encode(truth)] = np.inf
    best = float(off.min())
    if abs(best) < 1e-9:
        raise ArithmeticError("Half-edge comparison too close to rounding error")
    return best


def match_rows(ans,truth):
    return int(np.all(ans==truth,axis=1).sum())


def clocks(t):
    return round((perf_counter_ns()-t)/1000,2)


def assess(fit, s, a, linear, truth):
    n = len(truth)
    tc = encode(truth)
    p = fit.plan
    chosen = np.array_equal(p.cols,tc)
    # Failure is definitive whenever a different feasible plan has an exact
    # objective at least that of the truth. A strict witness suffices too.
    other = fit.alternate if chosen else p
    cert = fit.certificate
    status = "unresolved"
    if cert == "strict":
        status = "correct" if chosen else ("wrong" if p.integral else "fractional")
    elif other is not None:
        planted = lp.Plan(tc,np.ones(n,dtype=int),1,(1,1))
        vv = lp.exact_value(s,a,linear,other)
        tt = lp.exact_value(s,a,linear,planted)
        if vv == tt:
            status = "tied_truth"
        elif vv > tt:
            status = "beaten_truth"
    c = lp.triples(s if linear else lp.score(s,a))
    planted_score = float(c[tc].sum())
    hits = int(p.numer[p.cols == tc[p.cols//(n*n)]].sum())
    return dict(status=status, certificate=cert, gap=fit.slack, hit_numer=hits, denom=p.denom,
                integral=int(p.integral), candidate_truth=int(chosen),
                gain=fit.value-planted_score, support=len(p.cols), pivots=fit.pivots,
                rounds=fit.rounds, calls=fit.solves, pool=fit.columns)


def trial(cell, rep, key=SEED, retain=False):
    start=perf_counter_ns()
    obs, truth = draw(cell,rep,key)
    s = pairs(obs,cell.rho)
    a = cell.d*cell.rho**2
    norms = np.einsum("vij,vij->vi",obs,obs)
    data = dict(design=cell.design,n=cell.n,b10=cell.b10,rep=rep,draw_us=clocks(start))
    fits, errors = {}, {}
    for which in (METHODS if rep%2==0 else METHODS[::-1]):
        t=perf_counter_ns()
        try:
            fits[which] = lp.solve(s,a,which=="linear")
        except Exception:
            errors[which] = traceback.format_exc()
        data[which+"_us"]=clocks(t)
    t=perf_counter_ns()
    pair = hungarian(s)
    data["pair_us"] = clocks(t)
    t=perf_counter_ns()
    screen, kept, aborted = layered(s,norms,cell.rho,cell.d,cell.b)
    data["screen_us"] = clocks(t)
    # Ground truth is first used here.
    data.update(pair_rows=match_rows(pair,truth),screen_rows=match_rows(screen,truth),
                screen_kept=kept, screen_abort=int(aborted),half_slack=half_edge(s,truth))
    for which,fit in fits.items():
        result = assess(fit,s,a,which=="linear",truth)
        data.update({which+"_"+k:v for k,v in result.items()})
    for which in errors:
        data[which+"_status"]="error"
    if retain:
        return data,errors,s,a,fits,truth
    return data,errors
