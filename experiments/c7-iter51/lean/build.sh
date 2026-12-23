#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for f in Seven/Capacity Seven/Conversion Iter52 Geometry52 Proof52 Families52 Terminal52 Placement52 Rules52 Seed52 Soundness52 Check52; do
 echo "Checking $f"
 lean -o "$f.olean" "$PWD/$f.lean"
done
