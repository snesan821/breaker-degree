#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .work
export TMPDIR="$PWD/.work" XDG_CACHE_HOME="$PWD/.work/cache" RAYON_NUM_THREADS=1
if command -v tectonic >/dev/null; then
    exec nice -n 15 tectonic paper.tex
elif test -x .work/tectonic; then
    exec nice -n 15 .work/tectonic paper.tex
else
    for pass in 1 2; do
        nice -n 15 pdflatex -halt-on-error -interaction=nonstopmode paper.tex
    done
fi
