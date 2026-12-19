#!/usr/bin/env python3
"""Compare the text of the 4.36 port with the other two supplied source trees."""
import argparse
import difflib
import hashlib
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
NEW = {"OAI/Core36.lean", "OAI/Probability/DilutedSpin/Uniform36.lean"}
HEADERS = (
    "-- Lean 4.36.0 port of the finite-game proof.",
    "-- Modified for the Lean 4.36.0 port of OpenAI Family 221.",
)


def normalized(source):
    text = source.replace("PartOneProof", "OddSpin").replace("public import", "import")
    text = text.replace("import OAI.Core36", "import Mathlib")
    for line in text.splitlines():
        stripped = line.strip()
        if stripped and stripped not in ("module", "@[expose] public section"):
            if not stripped.startswith(HEADERS):
                yield stripped + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path, default=HERE.parents[1],
                        help="parent of the finite-game and family-221 directories")
    parser.add_argument("--raw", action="store_true", help="show even the mechanical edits")
    opts = parser.parse_args()
    root = opts.lean_root.resolve()
    manifest = root / "finite-game/tools/upstream.sha256"
    files = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, rel = line.split()
        origin = root / "family-221" / rel
        if hashlib.sha256(origin.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Upstream hash mismatch in {rel}")
        files[rel] = origin
    count = len(files)
    sources = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*.lean")}
    for rel in sources:
        if "/" not in rel:
            files[rel] = root / "finite-game" / rel
    if sources != set(files) | NEW:
        raise SystemExit(f"Unexpected set of port files: {sources ^ (set(files) | NEW)}")
    changed = 0
    for rel in sorted(files):
        old = files[rel].read_text(encoding="utf-8")
        new = (HERE / rel).read_text(encoding="utf-8")
        if opts.raw:
            left, right = old.splitlines(True), new.splitlines(True)
        else:
            left, right = list(normalized(old)), list(normalized(new))
        if left != right:
            changed += 1
            sys.stdout.writelines(difflib.unified_diff(
                left, right, fromfile=str(files[rel].relative_to(root)),
                tofile="odd-spin/compat/" + rel, n=1))
    for rel in sorted(NEW):
        sys.stdout.writelines(difflib.unified_diff(
            [], (HERE / rel).read_text(encoding="utf-8").splitlines(True),
            fromfile="/dev/null", tofile="odd-spin/compat/" + rel))
    print(f"Checked {count} original Family 221 hashes. Compared {len(files)} modules. "
          f"Differences in {changed} plus {len(NEW)} new helpers.", file=sys.stderr)


if __name__ == "__main__":
    main()
