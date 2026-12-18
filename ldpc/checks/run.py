"""Reproduce the numerical and source checks, then compare a clean PDF build."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
if not __debug__:
    raise SystemExit("Enable assertions for the checks.")
for name in ("erasure_check", "update_check", "finite_codes", "rank_sample", "curves", "statements"):
    cmd = [sys.executable, "-B", f"checks/{name}.py"]
    out = subprocess.check_output(cmd, cwd=root)
    if name in ("erasure_check", "update_check"):
        if out != (root / "checks" / (name + ".txt")).read_bytes():
            raise SystemExit(f"{name} differs from its reference output")
    print(out.decode().rstrip(), flush=True)
subprocess.run(["./build.sh", "--check"], cwd=root, check=True)
