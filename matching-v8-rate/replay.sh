#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
v=d5863e9c473904c60d985f12e27cbae98b8893e9
u=0a939e165ae0679b2c36bb6efc2550636bdbe60f
git clone -q --no-checkout "${1:-https://github.com/champagnej/c7-matching-9a.git}" "$d/v8"
git -C "$d/v8" checkout -q --detach "$v"
E=$d/v8
python3 - "$E/schedule.json" <<'PY'
import json,sys
from pathlib import Path
p=Path(sys.argv[1])
s=json.loads(p.read_bytes())
assert s['numerator']==3258852163679515000000000000000
s['numerator']+=180950*10**12
p.write_text(json.dumps(s,indent=2)+'\n')
PY
url="https://raw.githubusercontent.com/nazeeh111/open-mathematics/$u/problems/40-shannon-capacity-c7/matching"
curl -fsSL --retry 3 "$url/arxiv.tar.gz" -o "$d/base.tar.gz"
cd "$d"
echo "05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e  base.tar.gz" | shasum -a 256 -c -
tar xzf base.tar.gz anc
cd anc
curl -fsSL --retry 3 "$url/search.py" -o matching/search.py
git apply "$E/pools.patch"
echo "686b4d43639e29b223625c136fa430b17338a0954d61fca31dc0b8f57d684b29  matching/search.py" | shasum -a 256 -c -
cc -O3 -UNDEBUG -std=c11 audit/allpairs.c -o allpairs
cc -O3 -UNDEBUG -std=c11 audit/bilateral.c -o bilateral
if [ "${REBUILD:-0}" = 1 ]; then
    python3 "$E/verify.py" --slow
    cmp "$E/schedule-totals.json" "$here/schedule-totals.json"
else
    cp "$here/schedule-totals.json" "$E/"
fi
python3 "$E/audit_modes.py"
python3 "$E/expand_modes.py"
