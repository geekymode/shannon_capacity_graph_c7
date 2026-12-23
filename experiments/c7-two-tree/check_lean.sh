#!/bin/sh
# Run inside a Lake environment with Mathlib v4.36.0.
set -eu
cd "${1:?supply the directory created by replay.py --lean}"
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:${LEAN_PATH:-}"
sh build.sh
for mod in Seven.Capacity Seven.Conversion Iter52 Geometry52 Proof52 Families52 Terminal52 Placement52 Rules52 Seed52 Soundness52 Check52; do
    leanchecker -v "$mod"
done
