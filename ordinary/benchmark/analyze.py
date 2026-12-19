"""Fixed-design analysis. All rates are on [0,1]. Positive differences favor F."""
import csv
from collections import Counter
from hashlib import sha256
import json
from math import sqrt
from pathlib import Path
import sys

import numpy as np
from scipy.stats import beta, binomtest, norm

import experiment as ex

Z95 = float(norm.ppf(.975))


def wilson(k,n):
    p=k/n
    a=1+Z95**2/n
    mid=(p+Z95**2/(2*n))/a
    err=Z95*sqrt(p*(1-p)/n+Z95**2/(4*n*n))/a
    return max(0.,mid-err),min(1.,mid+err)


def cp(k,n,alpha=.025):
    return (0. if k==0 else float(beta.ppf(alpha/2,k,n-k+1)),
            1. if k==n else float(beta.ppf(1-alpha/2,k+1,n-k)))


def paired(f,l,n):
    # Each discordance count is marginally binomial. No independence of
    # F-only and L-only is needed for the union bound on their intervals.
    fl,fu=cp(f,n)
    ll,lu=cp(l,n)
    return fl-lu,fu-ll


def holm(ps):
    out=[1.]*len(ps)
    prev=0.
    for j,i in enumerate(sorted(range(len(ps)),key=ps.__getitem__)):
        prev=max(prev,(len(ps)-j)*ps[i])
        out[i]=min(prev,1.)
    return out


def read(cell,base):
    with (base/(cell.label+".csv")).open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==cell.count
    for i,r in enumerate(rows):
        assert [int(r[k]) for k in ("design","n","b10","rep")]==[cell.design,cell.n,cell.b10,i]
        for m in ex.METHODS:
            status=r[m+"_status"]
            assert status in ("correct","wrong","fractional","tied_truth","beaten_truth","unresolved","error")
            if status=="error":
                continue
            ok=status=="correct"
            assert ok==(r[m+"_certificate"]=="strict" and int(r[m+"_candidate_truth"])==1)
            if r[m+"_certificate"]=="strict":
                assert float(r[m+"_gap"])>0
            if ok:
                assert int(r[m+"_integral"])==1
                assert int(r[m+"_hit_numer"])==cell.n*int(r[m+"_denom"])
                assert abs(float(r[m+"_gain"]))<1e-6
            if status in ("wrong","fractional"):
                assert float(r[m+"_gain"])>=-1e-7
            assert int(r[m+"_pool"])<=cell.n**3
        if r["half_slack"] and float(r["half_slack"])>0:
            assert r["linear_status"] in ("correct","error","unresolved")
    return rows


def mean(values):
    return float(np.mean(list(values)))


def summarize(cell,rows):
    n,N=cell.n,len(rows)
    left=np.array([t["linear_status"]=="correct" for t in rows])
    right=np.array([t["transform_status"]=="correct" for t in rows])
    cert=np.array([bool(t["half_slack"]) and float(t["half_slack"])>0 for t in rows])
    l=int((left & ~right).sum())
    f=int((right & ~left).sum())
    lo,hi=paired(f,l,N)
    d=dict(group=ex.DESIGNS[cell.design][0],n=n,d=cell.d,b=cell.b,
           rho_decoder=cell.rho,cut_ratio=cell.cut,trials=N,
           both=int((left & right).sum()),linear_only=l,transform_only=f,
           neither=int((~left & ~right).sum()),delta=(f-l)/N,delta_lo=lo,delta_hi=hi,
           p_exact=binomtest(f,l+f).pvalue if l+f else 1.,p_holm="",
           half_pass=int(cert.sum()),half_fail_linear_exact=int((left & ~cert).sum()),
           fractional_linear_F_exact=sum(r["linear_status"]=="fractional" and r["transform_status"]=="correct" for r in rows),
           fractional_F_linear_exact=sum(r["transform_status"]=="fractional" and r["linear_status"]=="correct" for r in rows))
    for name,ok in zip(ex.METHODS,[left,right]):
        counts=Counter(r[name+"_status"] for r in rows)
        d[name+"_exact"]=int(ok.sum())
        d[name+"_rate"]=mean(ok)
        d[name+"_lo"],d[name+"_hi"]=wilson(int(ok.sum()),N)
        for cat in ("wrong","fractional","tied_truth","beaten_truth","unresolved","error"):
            d[name+"_"+cat]=counts[cat]
        available=[r for r in rows if r[name+"_status"]!="error"]
        d[name+"_non_integral"]=sum(int(r[name+"_integral"])==0 for r in available)
        d[name+"_equal"]=sum(r[name+"_certificate"]=="equal_alternative" for r in available)
        d[name+"_strict"]=sum(r[name+"_certificate"]=="strict" for r in available)
        d[name+"_mass"]=mean(int(r[name+"_hit_numer"])/(n*int(r[name+"_denom"])) for r in available)
        d[name+"_mean_pool"]=mean(int(r[name+"_pool"]) for r in available)
        d[name+"_mean_pivots"]=mean(int(r[name+"_pivots"]) for r in available)
    for tag in ("pair","screen"):
        d[tag+"_exact"]=sum(r[tag+"_rows"]==str(n) for r in rows)
        d[tag+"_mass"]=mean(int(r[tag+"_rows"])/n for r in rows if r[tag+"_rows"])
    d["screen_aborts"]=sum(r["screen_abort"]=="1" for r in rows)
    for tag in ("draw","linear","transform","pair","screen"):
        times=[float(r[tag+"_us"])/1000 for r in rows if r[tag+"_us"]]
        d[tag+"_ms"]=float(np.median(times))
        d[tag+"_p95_ms"]=float(np.quantile(times,.95))
    assert d["both"]+l==d["linear_exact"] and d["both"]+f==d["transform_exact"]
    return d


def aggregate(cells):
    N=sum(x["trials"] for x in cells)
    m=len(cells)
    assert all(x["trials"]==N//m for x in cells)
    keys="both linear_only transform_only neither half_pass half_fail_linear_exact fractional_linear_F_exact fractional_F_linear_exact".split()
    keys += [t+"_exact" for t in ("pair","screen")]
    keys += [t+"_"+k for t in ex.METHODS for k in
           ("exact","wrong","fractional","tied_truth","beaten_truth","unresolved","error","non_integral","equal","strict")]
    counts={k:sum(x[k] for x in cells) for k in keys}
    out=dict(trials=N,cells=m,**counts)
    delta=mean(x["delta"] for x in cells)
    var=sum(((x["linear_only"]+x["transform_only"])/x["trials"]-x["delta"]**2)
            /(x["trials"]-1) for x in cells)/m**2
    err=Z95*sqrt(var)
    # A cell group with no observed discordance warrants no zero-width normal interval.
    estimable=counts["linear_only"]+counts["transform_only"]>0
    out.update(delta=delta,delta_lo=delta-err if estimable else None,
               delta_hi=delta+err if estimable else None,paired_se=sqrt(var) if estimable else None)
    for tag in ("linear","transform","pair","screen"):
        out[tag+"_rate"]=counts[tag+"_exact"]/N
        out[tag+"_mass"]=mean(x[tag+"_mass"] for x in cells)
    out["truth_unique_linear_despite_half_failure"]=(
        counts["half_fail_linear_exact"]/(N-counts["half_pass"]) if N>counts["half_pass"] else None)
    out["sensitivity_low"]=delta-(counts["linear_error"]+counts["linear_unresolved"])/N
    out["sensitivity_high"]=delta+(counts["transform_error"]+counts["transform_unresolved"])/N
    return out


def savecsv(path,rows):
    with path.open("w", newline="") as out:
        w=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def main(base,output):
    info=json.loads((base/"run.json").read_text())
    assert info["seed"]==ex.SEED
    for path,h in info["sha256"].items():
        assert sha256(Path(__file__).with_name(path).read_bytes()).hexdigest()==h
    summary=[summarize(c,read(c,base)) for c in ex.cells()]
    mainrows=[r for r in summary if r["group"]=="main"]
    for r,p in zip(mainrows,holm([r["p_exact"] for r in mainrows])):
        r["p_holm"]=p
    primary=[r for r in mainrows if r["b"] in (2.2,2.5,2.8)]
    assert len(primary)==9 and all(2<r["cut_ratio"]<3 for r in primary)
    groups={"primary":primary,"main":mainrows}
    for n in ex.NS:
        groups["primary_"+str(n)]=[r for r in primary if r["n"]==n]
    for kind in ("example","null"):
        groups[kind]=[r for r in summary if r["group"]==kind]
    stats={k:aggregate(v) for k,v in groups.items()}
    output.mkdir(parents=True,exist_ok=True)
    savecsv(output/"by_cell.csv",summary)
    (output/"totals.json").write_text(json.dumps(stats,indent=2,allow_nan=False)+"\n")
    print(json.dumps(stats["primary"],indent=2))
    return stats


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
