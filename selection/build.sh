#!/bin/sh
# Three passes from a clean auxiliary directory. No shell escape or network.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--check) ;;
  *) echo "Usage: ./build.sh [--check]" >&2; exit 2 ;;
esac
if ! command -v pdflatex >/dev/null 2>&1; then
  echo "pdfLaTeX is required. See README.md." >&2
  exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/selection.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export SOURCE_DATE_EPOCH=1797465600 FORCE_SOURCE_DATE=1
(
  cd tex
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -file-line-error -halt-on-error \
      -interaction=nonstopmode -output-directory="$work" selection.tex \
      > "$work/pass-$pass.txt" 2>&1 || {
        tail -n 50 "$work/pass-$pass.txt" >&2
        exit 1
      }
  done
)
if grep -Ein 'warning[: (]|(over|under)full \\[hv]box|missing character:|undefined references|multiply defined|^!' "$work/selection.log"; then
  echo 'Final-pass TeX diagnostics require attention.' >&2
  exit 1
fi
python3 -B checks/references.py "$work/selection.aux"
if [ "${1:-}" = "--check" ]; then
  cmp "$work/selection.pdf" selection.pdf
  echo 'The clean rebuild is byte-identical to selection.pdf.'
else
  cp "$work/selection.pdf" selection.pdf
  echo 'Wrote selection.pdf.'
fi
