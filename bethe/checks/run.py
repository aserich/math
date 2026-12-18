"""Run the deterministic checks with Python's standard library."""

import runpy
from pathlib import Path


def main():
    if not __debug__:
        raise SystemExit("Enable assertions by running Python without -O.")
    for name in (
        "constraint",
        "degree_law",
        "taylor",
        "transition",
        "finite_graphs",
        "refinements",
        "statements",
    ):
        runpy.run_path(str(Path(__file__).with_name(name + ".py")), run_name="__main__")
    print("All seven checks passed.")


if __name__ == "__main__":
    main()
