"""Reproduce the finite checks and verify the statement excerpts."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def check_output(name):
    script = HERE / (name + ".py")
    reference = HERE / (name + ".txt")
    actual = subprocess.check_output([sys.executable, "-B", str(script)], cwd=HERE.parent)
    expected = reference.read_bytes()
    if actual != expected:
        diff = unified_diff(expected.decode().splitlines(True), actual.decode().splitlines(True),
                            fromfile=reference.name, tofile="new output")
        sys.stderr.writelines(diff)
        raise SystemExit(f"Output mismatch for {script.name}")
    print(f"{script.name} matched {reference.name} byte for byte", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for check in ("exhaust", "survey", "finite_lemmas"):
        check_output(check)
    subprocess.run([sys.executable, "-B", str(HERE / "statements.py")],
                   cwd=HERE.parent, check=True)
