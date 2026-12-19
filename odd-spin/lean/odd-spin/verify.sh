#!/bin/sh
# Checked roots are listed in Audit.lean. Run this script from any directory.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
export MATHLIB_NO_CACHE_ON_UPDATE=1
case "${1:-}" in
  --cache)
    # Request only the transitive dependencies of the actual imports.
    imports=$(find OddSpin compat -type f -name '*.lean' -exec \
      sed -n 's/^public import \(Mathlib\.[^ ]*\)$/\1/p; s/^import \(Mathlib\.[^ ]*\)$/\1/p' {} + | sort -u)
    test -n "$imports"
    nice -n 15 lake exe cache get $imports
    shift
    ;;
esac
if [ "$#" -gt 1 ]; then
  echo "Usage: ./verify.sh [--cache] [--replay | --corollary]" >&2
  exit 2
fi
lean --version
case "${1:-}" in
  --corollary)
    module=OddSpin.Separation
    nice -n 15 lake build "$module"
    nice -n 15 lake env lean -j1 --stdin <<'END'
import OddSpin.Separation
#check OddSpin.Statement.corollary_one_one
#print axioms OddSpin.Statement.corollary_one_one
END
    ;;
  ""|--replay)
    module=OddSpin
    nice -n 15 lake build
    nice -n 15 lake env lean -j1 Audit.lean
    if [ "$#" -eq 0 ]; then exit 0; fi
    ;;
  *) echo "Usage: ./verify.sh [--cache] [--replay | --corollary]" >&2; exit 2 ;;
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
if [ "$1" = --corollary ]; then
  roots=OddSpin.Statement.corollary_one_one
  n=1
else
  roots=$(sed -n 's/^  ``\(OddSpin\.[A-Za-z0-9_.]*\),\{0,1\}$/\1/p' Audit.lean)
  test -n "$roots"
  # Each audited source line should yield exactly one name for leanexport.
  n=$(printf '%s\n' "$roots" | wc -l | tr -d ' ')
  test "$n" = "$(grep -c '^  ``' Audit.lean)"
fi
printf 'Number of exported roots: %s\n' "$n"
nice -n 15 lake env "$tools/leanexport" "$module" -- $roots > "$tmp/roots.ndjson"
test -s "$tmp/roots.ndjson"
printf 'Bytes in replay input: %s\n' "$(wc -c < "$tmp/roots.ndjson" | tr -d ' ')"
if [ "$1" = --corollary ]; then
  echo "Sole export root: $roots"
  python3 tools/corollary.py "$tmp/roots.ndjson"
fi
if command -v shasum >/dev/null 2>&1; then
  printf 'SHA256 of replay input: '
  shasum -a 256 < "$tmp/roots.ndjson" | cut -d' ' -f1
elif command -v sha256sum >/dev/null 2>&1; then
  printf 'SHA256 of replay input: '
  sha256sum < "$tmp/roots.ndjson" | cut -d' ' -f1
fi
printf '{"use_stdin":false,"export_file_path":"%s/roots.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}\n' "$tmp" > "$tmp/nanoda.json"
nice -n 15 "$tools/leanchecker" --from-export "$tmp/roots.ndjson"
echo 'Lean kernel replay passed'
nice -n 15 "$tools/lean4lean" --import "$tmp/roots.ndjson"
echo 'Lean4Lean replay passed'
nice -n 15 "$tools/nanoda_bin" "$tmp/nanoda.json"
echo 'Nanoda replay passed'
