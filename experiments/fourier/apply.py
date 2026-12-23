"""Apply the saved graph and numerical changes to a scratch copy of the tree trial."""

from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
trial = Path(sys.argv[1])
base, schedule = trial / 'base.json', trial / 'schedule.json'
before = 'f42e620b6c46676256b60b71a12f25223f4cf57c240a496de7dd6f1a57705b1a'
after = '7c096555dc00a8ff2e9509b9d6576c03631411294178d222c43347ef55e6cb51'
assert sha256(base.read_bytes()).hexdigest() == before
assert (
    sha256(schedule.read_bytes()).hexdigest()
    == 'bcace206c018c897e52bab317b7b3a1b8c2c716624e4eb820225f096242fcf27'
)

plan = json.loads(base.read_bytes())
r = plan['refinement']
edits = json.loads((here / 'graph.json').read_bytes())
assert len(r['nodes']) == 1270 and r['roots'][0] == edits['roots'][0]
assert r['additional'].keys().isdisjoint(edits['additional'])
r['additional'].update(edits['additional'])
r['nodes'].extend(edits['nodes'])
r['roots'] = edits['roots']
raw = json.dumps(plan).encode()
assert sha256(raw).hexdigest() == after

s = json.loads(schedule.read_bytes())
w = json.loads((here / 'weights.json').read_bytes())
assert s['numerator'] == 3258852559250000000000000000000
assert w['numerator'] == 3258852560175694000000000000000
for key in ('x', 'u'):
    assert len(w[key]) == 72 and all(type(v) is int and v > 0 for v in w[key])
    s[key] = w[key]
s['numerator'] = w['numerator']
for group, values in zip(s['policies'], w['policies'], strict=True):
    assert sum(values) == 10**42
    for item, n in zip(group, values, strict=True):
        assert type(n) is int and n > 0
        if item[1] == -1:
            assert item[0] == n
        item[0] = n
assert [row[3] for row in s['modes']] == w['modes']
for item, n in zip(s['variants'], w['variants'], strict=True):
    assert type(n) is int and n > 0
    item[2] = n
sched = (json.dumps(s, indent=2) + '\n').encode()
assert (
    sha256(sched).hexdigest()
    == 'e11d6297caa78a3bebefe89547d1ffe66702b3d9a308d320a4d84ba17293f724'
)

# Each reader pins its input. Only the base digest changes in these files.
for name in ('schedule_base.py', 'audit_modes.py', 'expand_modes.py'):
    reader = trial / name
    data = reader.read_bytes()
    assert data.count(before.encode()) == 1
    reader.write_bytes(data.replace(before.encode(), after.encode()))
base.write_bytes(raw)
schedule.write_bytes(sched)
print(
    'PASS 6259 nodes, unchanged atoms and mode masses, matching graph and schedule digests'
)
