#!/bin/sh
# Build outside the source directory. Use --check to reproduce the supplied PDF.
set -eu
cd "$(dirname "$0")"
case "$#" in 0) ;; 1) test "$1" = --check || exit 2 ;; *) exit 2 ;; esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for pass in 1 2 3
do
  (cd tex && pdflatex -halt-on-error -interaction=nonstopmode -file-line-error \
    -output-directory="$out" hj.tex) >"$out/stdout" || { tail -40 "$out/stdout"; exit 1; }
done
if grep -Ei 'warning[: (]|^Overfull|^Underfull|undefined references' "$out/hj.log"; then exit 1; fi
if test "$#" -eq 1; then
  cmp "$out/hj.pdf" hj.pdf
  echo "PDF reproduced byte for byte"
else
  cp "$out/hj.pdf" hj.pdf
fi
