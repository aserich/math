# Reproduce the Gaussian study

The saved results and analysis scripts are portable within this directory. [PLAN.md](PLAN.md) records the study design and [DATA.md](DATA.md) describes the columns. The reference run used CPython 3.12.16, NumPy 2.5.5 and SciPy 1.18.1 with its bundled HiGHS 1.12.0 on an Apple M5. The figure used Matplotlib 3.11.2. No GPU, cloud account, keys, local ciphers or Lean installation is needed for this study.

## Check the saved work

Run these commands from this directory with Python 3.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B verify_examples.py
~~~

For numerical reproduction, install the pinned CPU packages in an isolated Python 3.12 environment or use an existing environment that contains them.

~~~sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
export PYTHON="$PWD/.venv/bin/python"
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
"$PYTHON" -B -m unittest -v test_benchmark
"$PYTHON" -B analyze.py results reanalysis
cmp reanalysis/by_cell.csv summary/by_cell.csv
cmp reanalysis/totals.json summary/totals.json
~~~

The analysis reads all 33 CSV files and checks the generator, solver and plan hashes recorded at run time. The final comparisons check for identical analysis outputs. Small differences in the last digits can occur with other versions or platforms. Solver times on newly generated trials will differ. To redo the additional integer optimization and independent numerical checks on the existing results, run

~~~sh
nice -n 15 "$PYTHON" -B integer_check.py results reanalysis
nice -n 15 "$PYTHON" -B validate.py results reanalysis
~~~

## Recreate all observations

~~~sh
PYTHON="$PYTHON" ./reproduce.sh replay
~~~

Choose a new directory name for a fresh replay. The script uses one low-priority worker. It runs the tests and creates a new results directory, statistics and diagnostic checks. To resume a stopped simulation, run **run.py** with the same Python environment and the existing replay results directory. Complete CSV files are reused. Any incomplete cell starts over from its deterministic seed stream. Re-run the analysis and diagnostics afterwards. Use Matplotlib to regenerate the chart if desired.

~~~sh
"$PYTHON" -m pip install matplotlib==3.11.2
"$PYTHON" -B plot.py replay/summary
~~~

The [standalone examples](examples.json) were selected after inspection. The file **make_examples.py** reconstructs them from the saved results and overwrites that example file. Run it only in a working copy if preserving the checksums is important.
