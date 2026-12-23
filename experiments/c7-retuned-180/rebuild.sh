#!/bin/bash
# Compile the exported proof from the supplied source without regenerating it.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh final
for f in Iter52 Geometry52 Seven/Capacity Seven/Conversion Bridge Proof52 Families52 Terminal52 Placement52 Rules52 Seed52 Soundness52 Check52 Words; do
    echo "Checking $f"
    lean -o "$f.olean" "$PWD/$f.lean"
done
cd ..
bash check.sh
