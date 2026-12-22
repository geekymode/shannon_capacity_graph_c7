#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mt="$here/../matching-ternary"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
# Keep the nine-part input stable if the sibling certificate changes.
rev=8cfd3bdc33f891ecf08d586f574b2e7ae5a9e4cb
if ! echo "7e62bd11dd75f0ba6f872f4940676b621527a53bf9373ba5f1a75e65d41d37e7  $mt/packings.json" | shasum -a 256 -c - >/dev/null 2>&1; then
    git -C "$here/.." archive -o "$d/nine.tar" "$rev" matching-ternary
    tar xf "$d/nine.tar" -C "$d"
    mt="$d/matching-ternary"
fi
v=4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c
u=0a939e165ae0679b2c36bb6efc2550636bdbe60f
git clone -q --no-checkout "${1:-https://github.com/champagnej/c7-matching-9a.git}" "$d/source"
git -C "$d/source" checkout -q --detach "$v"
E=$d/source/v14/trial60
python3 -B "$mt/pack.py" "$E/tiles.py"
python3 -B "$mt/refit.py" "$E/schedule.json"
python3 -B "$mt/scope.py" "$E"
python3 -B "$E/geometry.py"
python3 - "$E/schedule.json" <<'PY'
import json, sys
from hashlib import sha256
from pathlib import Path
p = Path(sys.argv[1])
s = json.loads(p.read_bytes())
assert s['numerator'] == 3258852543150000000000000000000
s['numerator'] += 92100000000000000
raw = (json.dumps(s, indent=2) + '\n').encode()
assert sha256(raw).hexdigest() == 'bd0e9ba54033d4c6d5c136a22dd95cde82337e9e93dedd040d44bc010fda5ca4'
p.write_bytes(raw)
print('PASS single numerator delta +92100000000000000 ->', s['numerator'])
PY
url="https://raw.githubusercontent.com/nazeeh111/open-mathematics/$u/problems/40-shannon-capacity-c7/matching"
curl -fsSL --retry 3 "$url/arxiv.tar.gz" -o "$d/base.tar.gz"
cd "$d"
echo "05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e  base.tar.gz" | shasum -a 256 -c -
tar xzf base.tar.gz anc
cd anc
curl -fsSL --retry 3 "$url/search.py" -o matching/search.py
git apply "$E/../pools.patch"
echo "686b4d43639e29b223625c136fa430b17338a0954d61fca31dc0b8f57d684b29  matching/search.py" | shasum -a 256 -c -
cc -O3 -UNDEBUG -std=c11 audit/allpairs.c -o allpairs
cc -O3 -UNDEBUG -std=c11 audit/bilateral.c -o bilateral
if [ "${REBUILD:-0}" = 1 ]; then
    if python3 -c 'import gmpy2' 2>/dev/null; then
        python3 -Bu "$E/verify.py"
    else
        python3 -Bu "$E/verify.py" --slow
    fi
    cmp "$E/schedule-totals.json" "$here/schedule-totals.json"
else
    cp "$here/schedule-totals.json" "$E/"
fi
python3 -Bu "$E/audit_modes.py"
python3 -Bu "$mt/Lean/export_tables.py" "$E"
mkdir -p "$d/lean_work/Lean"
cp "$mt/packings.json" "$E/schedule-totals.json" "$E/tables.json" "$d/lean_work/"
python3 - "$mt/weights.json" "$d/lean_work/weights.json" <<'PY'
import json, sys
from pathlib import Path
w = json.loads(Path(sys.argv[1]).read_bytes())
assert w['numerator'] == 3258852543150000000000000000000
w['numerator'] = 3258852543150092100000000000000
Path(sys.argv[2]).write_text(json.dumps(w, indent=2) + '\n')
PY
cp "$mt/Lean/Core.txt" "$mt/Lean/Balance.txt" "$mt/Lean/generate.py" "$mt/Lean/lean-toolchain" "$d/lean_work/Lean/"
python3 - "$d/lean_work/Lean/generate.py" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
old = 'theorem improved : threshold > 3258852541740000000000000000000 := by decide'
new = 'theorem improved : threshold > 3258852543150000000000000000000 := by decide'
assert old in s
p.write_text(s.replace(old, new))
PY
cd "$d/lean_work/Lean"
python3 generate.py ..
lean Certificate.lean
