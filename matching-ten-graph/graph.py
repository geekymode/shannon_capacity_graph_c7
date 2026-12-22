"""Reconstruct the combined refinement from the two published node tables."""
import json
import sys
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
base = Path(sys.argv[1])
before = '9e12f9cdae16033f283e30d92a84dae4ca3f5a2cf030805371273ce3b04e5936'
after = '299087f459ec069a2a9b8594d9ae519f853b6dfac0dcf1208ecf41e812f774d3'
assert sha256(base.read_bytes()).hexdigest() == before
plan = json.loads(base.read_bytes())
r = plan['refinement']
src = Path(__file__).resolve().parents[1] / 'matching-v8-graph' / 'graph.json'
assert sha256(src.read_bytes()).hexdigest() == '8d341b711c312877a7a607e0a4302df5209a06094144dfa0933d419c87c1d046'
g = json.loads(src.read_bytes())
offset = len(r['nodes'])
assert offset == 340 and len(g['nodes']) == 656
names = {k: 'v8_' + k for k in g['additional']}
for name, points in g['additional'].items():
    assert names[name] not in plan['atoms'] and names[name] not in r['additional']
    r['additional'][names[name]] = points

def translate(i):
    return offset + i if i >= 0 else i

for node in g['nodes']:
    if isinstance(node, str):
        r['nodes'].append(names.get(node, node))
    else:
        r['nodes'].append([[translate(a), translate(b)] for a, b in node])
assert len(r['roots']) == len(g['roots']) == 9
for width in range(3, 10):
    r['roots'][width-1] = {k: translate(i) for k, i in g['roots'][width-1].items()}
r['reshaped'] = True
raw = json.dumps(plan).encode()
assert sha256(raw).hexdigest() == after
for filename in ('schedule_base.py', 'audit_modes.py', 'expand_modes.py'):
    reader = base.with_name(filename)
    code = reader.read_bytes()
    assert code.count(before.encode()) == 1
    reader.write_bytes(code.replace(before.encode(), after.encode()))
base.write_bytes(raw)
print('PASS 340 + 656 nodes, refreshed root tables for widths 3 through 9')
