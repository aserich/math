"""Run numerical diagnostics and check the recorded proof statements."""
from pathlib import Path
import subprocess
import sys

checks = Path(__file__).resolve().parent
if __name__ == "__main__":
    def command(name):
        return [sys.executable, "-B", str(checks / (name + ".py"))]

    actual = subprocess.check_output(command("examples"))
    if actual != (checks / "examples.txt").read_bytes():
        raise SystemExit("Unexpected output from examples.py")
    print("Exact example checks match examples.txt", flush=True)
    for name in ("finite_identities", "components", "statements"):
        subprocess.run(command(name), check=True)
