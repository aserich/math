#!/bin/sh
# Use a separate destination for a new run, leaving the archived observations intact.
set -eu
if [ "$#" -ne 1 ]; then
  echo 'Usage: PYTHON=python3 ./reproduce.sh NEW_DIRECTORY' >&2
  exit 2
fi
case "$1" in /*) dest=$1 ;; *) dest=$PWD/$1 ;; esac
cd "$(dirname "$0")"
mkdir "$dest"
export OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1 OPENBLAS_NUM_THREADS=1 BLIS_NUM_THREADS=1
export MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 ACCELERATE_NTHREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
p=${PYTHON:-python3}
shasum -a 256 -c PLAN.sha256
nice -n 15 "$p" -m unittest -v test_benchmark
nice -n 15 "$p" verify_examples.py
nice -n 15 "$p" -u run.py "$dest/results"
nice -n 15 "$p" analyze.py "$dest/results" "$dest/summary"
nice -n 15 "$p" integer_check.py "$dest/results" "$dest/summary"
nice -n 15 "$p" validate.py "$dest/results" "$dest/summary"
if "$p" -c 'import matplotlib' >/dev/null 2>&1; then
  nice -n 15 "$p" plot.py "$dest/summary"
fi
