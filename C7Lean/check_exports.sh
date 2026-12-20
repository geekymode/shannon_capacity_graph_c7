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
mkdir -p "$tmp/matchlab" "$tmp/C7Lean/Seven" "$tmp/matching-coupled-9a"
tar -xzf "$archive" -C "$tmp/matchlab" anc
cp "$here"/generate_*.py "$tmp/C7Lean/"
cp "$here/../matching-coupled-9a/plan.json" "$here/../matching-coupled-9a/proof.json" "$tmp/matching-coupled-9a/"
cd "$tmp/C7Lean"
python3 -IB generate_five.py > Seven/Five.lean
cmp Seven/Five.lean "$here/Seven/Five.lean"
python3 -IB generate_dag.py
cmp Seven/Dag.lean "$here/Seven/Dag.lean"
python3 -IB generate_balance.py
python3 -IB - "$here/Seven/Tables.lean" <<'PY'
from pathlib import Path
import sys
def data(path):
    prefix, marker, _ = Path(path).read_bytes().partition(b'\ndef multiplicity (r : Row)')
    if not marker or b'def rows : List Row' not in prefix:
        raise SystemExit(f'Unexpected declaration layout in {path}')
    return prefix
if data('Seven/Balance.lean') != data(sys.argv[1]):
    raise SystemExit('Mismatch in the exported signature data')
print('PASS Five.lean, Dag.lean, and the complete data prefix of Tables.lean')
PY
