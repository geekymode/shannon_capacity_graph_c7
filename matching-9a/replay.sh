#!/bin/sh
# Run from any directory. Optionally supply an already downloaded upstream archive.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
archive=${1:-"$tmp/arxiv.tar.gz"}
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
tar -xzf "$archive" -C "$tmp" anc
cd "$tmp/anc"
python3 -IB - "$here/update.json" <<'PY'
import sys
from pathlib import Path
import json
p = json.loads(Path('matching/offers-plan.json').read_bytes())
assert p['numerator'] == 3258852124626000000000000000000
delta = json.loads(Path(sys.argv[1]).read_bytes())
assert set(delta) == {'numerator','x','u','leaf','append','roots'}
assert delta['numerator'] == 3258852125660849900000000000000
r = p['refinement']
assert len(r['nodes']) == 162 and 'local167' not in r['additional']
r['additional']['local167'] = delta.pop('leaf')
r['nodes'].extend(delta.pop('append'))
for width, label, node in delta.pop('roots'):
    assert 3 <= width <= 9 and label in r['roots'][width-1]
    r['roots'][width-1][label] = node
p.update(delta)
Path('plan.json').write_text(json.dumps(p))
PY
python3 -IB -c 'import sys,runpy;sys.path.insert(0,"matching");runpy.run_path("matching/bilateral.py",run_name="__main__")' \
    --plan plan.json --save proof.json
cmp proof.json "$here/proof.json"
cc -O3 -std=c11 audit/allpairs.c -o allpairs
cc -O3 -std=c11 audit/bilateral.c -o bilateral
python3 -IB audit/bilateral.py ./allpairs ./bilateral plan.json proof.json
python3 -IB audit/spread.py --plan plan.json --claim proof.json
