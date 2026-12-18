#!/bin/sh
# Checked roots are listed in Audit.lean. Run this script from any directory.
set -eu
unset LEAN_PATH
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
case "${1:-}" in
  --cache)
    # Request only the transitive dependencies of the actual imports.
    imports=$(sed -n 's/^public import \(Mathlib\.[^ ]*\)$/\1/p' OddSpin/*.lean | sort -u)
    test -n "$imports"
    nice -n 15 lake exe cache get $imports
    shift
    ;;
esac
lean --version
nice -n 15 lake build
nice -n 15 lake env lean -j1 Audit.lean
echo 'Theorem roots passed'
case "${1:-}" in
  "") exit 0 ;;
  --replay) ;;
  *) echo "Usage: ./verify.sh [--cache] [--replay]" >&2; exit 2 ;;
esac
# Export the theorem roots and their dependencies. Each kernel reads the
# same standalone file. A fresh directory prevents reuse across builds.
tmp=$(mktemp -d .lake/replay.XXXXXXXX)
cleanup () {
  for file in "$tmp/roots.ndjson" "$tmp/nanoda.json"; do
    if [ -f "$file" ]; then unlink "$file"; fi
  done
  rmdir "$tmp"
}
trap cleanup EXIT
tools=$(lean --print-prefix)/bin
(cd "$tools" && shasum -a 256 leanexport leanchecker lean4lean nanoda_bin)
roots=$(sed -n 's/^  ``\([^, ]*\),\{0,1\}$/\1/p' Audit.lean)
test -n "$roots"
count=$(printf '%s\n' "$roots" | sort -u | wc -l | tr -d ' ')
[ "$count" -eq 198 ] || { echo 'Expected exactly 198 distinct roots' >&2; exit 1; }
printf 'Exporting %s audited declarations\n' "$count"
set -f
set -- $roots
test "$#" -eq "$count"
nice -n 15 lake env "$tools/leanexport" Release -- "$@" > "$tmp/roots.ndjson"
test -s "$tmp/roots.ndjson"
nice -n 15 python3 -B - "$tmp/roots.ndjson" <<'EXPORT_PY'
import re, json, hashlib, sys
from pathlib import Path
ALLOW = {"propext", "Classical.choice", "Quot.sound"}

def require(test, message):
    if not test:
        raise ValueError(message)

def roots(d):
    return re.findall(r"^  ``([^,\s]+),?$", (d / "Audit.lean").read_text(), re.M)

def check_export(path, names):
    """Match actual declaration records, independently of the shell argument list."""
    wanted = {tuple(n.split(".")): n for n in names}
    expected = {tuple(n.split(".")) for n in ALLOW}
    prefixes = {t[:i] for t in (set(wanted) | expected) for i in range(len(t) + 1)}
    ids = {0: ()}
    found, axioms = set(), set()
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        first = next(f)
        h.update(first)
        meta = json.loads(first)["meta"]
        require(meta["format"]["version"].startswith("3."), "unknown export format")
        print("Export format", meta["format"]["version"], "using Lean", meta["lean"]["version"])
        for line in f:
            h.update(line)
            if line.startswith(b'{"in":'):
                node = json.loads(line)
                if "str" in node and node["str"]["pre"] in ids:
                    value = ids[node["str"]["pre"]] + (node["str"]["str"],)
                    if value in prefixes:
                        ids[node["in"]] = value
                continue
            if not line.startswith((b'{"thm":', b'{"axiom":', b'{"def":', b'{"opaque":')):
                continue
            kind, decl = next(iter(json.loads(line).items()))
            key = ids.get(decl["name"])
            if kind == "axiom":
                require(key in expected, f"extra axiom at name index {decl['name']}")
                axioms.add(".".join(key))
            if key in wanted:
                name = wanted[key]
                require(kind == "thm" and "value" in decl, f"missing proof term for {name} ({kind})")
                require(name not in found, f"duplicate theorem record {name}")
                found.add(name)
    missing = set(names) - found
    require(not missing, f"{len(missing)} theorem records missing, including {sorted(missing)[:4]}")
    print(f"Matched {len(found)} theorem records with proof terms")
    print("Exported axioms", ", ".join(sorted(axioms)))
    print("Export SHA-256", h.hexdigest())

check_export(sys.argv[1], roots(Path('.')))
EXPORT_PY
printf '{"use_stdin":false,"export_file_path":"%s/roots.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}\n' "$tmp" > "$tmp/nanoda.json"
nice -n 15 "$tools/leanchecker" --from-export "$tmp/roots.ndjson"
echo 'Lean kernel replay passed'
nice -n 15 "$tools/lean4lean" --import "$tmp/roots.ndjson"
echo 'Lean4Lean replay passed'
nice -n 15 "$tools/nanoda_bin" "$tmp/nanoda.json"
echo 'Nanoda replay passed'
python3 -B - "$tmp/roots.ndjson" <<'PY_END'
import hashlib,sys
with open(sys.argv[1],'rb') as f: print('Replayed SHA-256',hashlib.file_digest(f,'sha256').hexdigest())
PY_END
