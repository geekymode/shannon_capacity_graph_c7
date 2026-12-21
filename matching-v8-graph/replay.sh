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
python3 - "$E" "$here" <<'PY'
import hashlib,json,sys
from pathlib import Path
E,here=Path(sys.argv[1]),Path(sys.argv[2])
old='373a68412da444f38b7830453e8b4f7cdc6ce20a668ed2d2e2f798cfabb65088'
new='3ec69d5d8e5999084d3e5eb77fe5206ff5e9bcffa25a44eada9f0e4ef0a2d3b2'
raw=(E/'base.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()==old
base=json.loads(raw)
base['refinement']=json.loads((here/'graph.json').read_bytes())
raw=(json.dumps(base,separators=(',',':'))+'\n').encode()
assert hashlib.sha256(raw).hexdigest()==new
(E/'base.json').write_bytes(raw)
s=json.loads((E/'schedule.json').read_bytes())
assert s['numerator']==3258852163679515000000000000000
p=json.loads((here/'prices.json').read_bytes())
assert set(p)=={'numerator','x'} and len(p['x'])==72 and p['numerator']==3258852164099356190000000000000
s.update(p)
(E/'schedule.json').write_text(json.dumps(s,indent=2)+'\n')
for name in ('schedule_base.py','audit_modes.py','expand_modes.py'):
    src=(E/name).read_text()
    assert src.count(old)==1
    (E/name).write_text(src.replace(old,new))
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
python3 "$E/verify.py" --slow
python3 "$E/audit_modes.py"
python3 "$E/expand_modes.py"
