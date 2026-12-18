"""Run the release checks from any directory. Kernel replay is separate."""

import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
for script in ["references", "statements", "bounds", "finite", "grids"]:
    subprocess.run(
        [sys.executable, "-B", root / "checks" / (script + ".py")], cwd=root, check=True
    )
subprocess.run(["./build.sh", "--check"], cwd=root, check=True)
