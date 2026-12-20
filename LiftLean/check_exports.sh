#!/bin/sh
# Recreate the Lean data from the published matching witness in a temporary tree.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
archive=${1:-"$tmp/base.tar.gz"}
if [ "$#" -eq 0 ]; then
    curl -fsSL --retry 3 -o "$archive" \
        https://raw.githubusercontent.com/nazeeh111/open-mathematics/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz
fi
python3 -IB - "$archive" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
if sha256(Path(sys.argv[1]).read_bytes()).hexdigest() != '05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e':
    raise SystemExit('Unexpected upstream archive digest')
PY
mkdir -p "$tmp/matchlab" "$tmp/LiftLean/Seven" "$tmp/matching-lift-9a"
tar -xzf "$archive" -C "$tmp/matchlab" anc
cp "$here"/generate_*.py "$tmp/LiftLean/"
cp "$here/../matching-lift-9a/plan.json" "$here/../matching-lift-9a/proof.json" "$tmp/matching-lift-9a/"
cd "$tmp/LiftLean"
python3 -IB generate_dag.py
cmp Seven/Dag.lean "$here/Seven/Dag.lean"
python3 -IB generate_balance.py
cmp Seven/Balance.lean "$here/Seven/Balance.lean"
echo 'PASS Dag.lean and Balance.lean match byte for byte'
