#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
mkdir -p .build
export TMPDIR="$PWD/.build"
if [[ -z ${PACKAGES:-} ]]; then
    export MATHLIB_NO_CACHE_ON_UPDATE=1 MATHLIB_CACHE_DIR="$PWD/.build/cache"
    if [[ ! -f lake-manifest.json ]]; then nice -n 15 lake update; fi
    mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' *.lean)
    nice -n 15 lake exe cache get "${imports[@]}"
    PACKAGES="$PWD/.lake/packages"
fi
export LEAN_PATH="$PWD/.build"
for lib in "$PACKAGES"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
nice -n 15 lean --version
for name in PolynomialChoice Tickets Reserves Strategy Breaker Bounds Endpoint; do
    echo "Checking $name"
    nice -n 15 lean -j1 -DElab.async=false -M7100 -o ".build/$name.olean" "$name.lean"
    if [[ ${REPLAY:-0} == 1 ]]; then nice -n 15 leanchecker -v "$name"; fi
done
