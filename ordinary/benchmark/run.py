"""Single-worker benchmark driver. Uses a fresh output directory or resumes full cells."""
import os
for name in ("OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OMP_NUM_THREADS",
             "OMP_THREAD_LIMIT","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS",
             "ACCELERATE_NTHREADS"):
    os.environ[name]="1"

import argparse
import csv
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import platform
import resource
import sys
import time
import traceback

import numpy as np
import scipy
from scipy.optimize._highspy import _core
import experiment as ex

BASE = Path(__file__).resolve().parent
DESIGN_HASH = "4370a5fb2842cc81de14f58a08b4a9b7b6d489ce858b4fd05a6d89a5a0a9197b"
COMMON = "design n b10 rep draw_us pair_rows pair_us screen_rows screen_us screen_kept screen_abort half_slack"
METRICS = "status us certificate gap hit_numer denom integral candidate_truth gain support pivots rounds calls pool"
FIELDS = COMMON.split() + [m+"_"+field for m in ex.METHODS for field in METRICS.split()]


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=="darwin" else 1024)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def meta():
    hashes = {p:digest(BASE/p) for p in ("PLAN.md","run.py","solver.py","experiment.py")}
    if hashes["PLAN.md"] != DESIGN_HASH:
        raise RuntimeError("Design mismatch")
    version = ".".join(str(getattr(_core,"HIGHS_VERSION_"+x)) for x in ("MAJOR","MINOR","PATCH"))
    return {"sha256":hashes, "seed":ex.SEED, "numpy":np.__version__, "scipy":scipy.__version__,
            "highs":version, "python":platform.python_version(), "platform":platform.platform(),
            "thread_limit":1, "worker_count":1, "n_cells":len(ex.cells()),
            "n_pairs":sum(c.count for c in ex.cells())}


def run(cell,out):
    f = out/(cell.label+".csv")
    if f.exists():
        if sum(1 for _ in f.open()) != cell.count+1:
            raise RuntimeError(f"Incomplete output {f}")
        return
    start=time.perf_counter()
    failures=0
    print(stamp(),cell.label,"start",cell.count,"d",cell.d,"rho",round(cell.rho,6),
          "cut/log(n)",round(cell.cut,5),flush=True)
    temporary = f.with_suffix(".part")
    with temporary.open("w",newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        for rep in range(cell.count):
            try:
                data, errors = ex.trial(cell,rep)
            except Exception:
                data = dict(design=cell.design,n=cell.n,b10=cell.b10,rep=rep,
                            linear_status="error", transform_status="error")
                errors={"trial": traceback.format_exc()}
            writer.writerow(data)
            if errors:
                failures+=1
                with (out/"errors.jsonl").open("a") as err:
                    print(json.dumps({"cell":cell.label,"rep":rep,"errors":errors}),file=err)
                if failures==1:
                    print(cell.label,rep,errors,flush=True)
            if (rep+1)%100==0:
                stream.flush()
            if (rep+1)%500==0 or rep+1==cell.count:
                print(stamp(),cell.label,rep+1,"elapsed_s",round(time.perf_counter()-start,2),
                      "peak_MiB",round(rss(),1),"errors",failures,flush=True)
    temporary.replace(f)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("output",type=Path)
    directory=ap.parse_args().output
    directory.mkdir(exist_ok=True,parents=True)
    info=meta()
    index=directory/"run.json"
    if index.exists():
        old=json.loads(index.read_text())
        if any(old[k]!=v for k,v in info.items()):
            raise RuntimeError("Changed code or environment. Use a new output directory.")
    else:
        index.write_text(json.dumps(dict(info,started=stamp()),indent=2)+"\n")
    t0=time.perf_counter()
    for cell in ex.cells():
        run(cell,directory)
    print("Finished",stamp(),"seconds",round(time.perf_counter()-t0,2),"peak_MiB",round(rss(),1))


if __name__=="__main__":
    main()
