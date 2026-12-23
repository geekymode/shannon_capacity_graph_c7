"""Apply the dual right-branch arms, 3-level recipe, 1,294-node DAG, coup 41/42, and refitted schedule
to a fresh Champagne right-branch test directory."""
from hashlib import sha256
import json
import shutil
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
trial, prior = map(Path, sys.argv[1:])
here = Path(__file__).resolve().parent


def pinned(path, expected):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == expected, path.name
    return json.loads(data)


old = 'c678b5f20d1df7fb5b68497ec36bde7343bc787ae94c5a13f607d76dd989cd03'
base = pinned(trial / 'base.json', old)
source = pinned(prior / 'base.json', 'a432621409dbe9395797bbb787154af0e59122af695c0604dcf5f9498455f1b7')

# 1. Extend public refinement DAG 340 -> 1,294 and switch coup 41/42 to (23, 8/9, 9)
graph = source['refinement']
assert len(graph['nodes']) == 1294
assert graph['nodes'][:340] == base['refinement']['nodes']
base['refinement'] = graph
assert base['private'][23 - 19] == source['private'][23 - 19]
for i, width in [(41, 8), (42, 9)]:
    q = base['couplings'][i]['query']
    assert q == [2, 1, 25, width, 9]
    shape = [23, width, 9]
    assert all(row[0] not in (q[2:], shape) for row in base['custom'])
    entry, = [row for row in source['custom'] if row[0] == shape]
    assert len(entry[1]) == 12
    base['custom'].append(entry)
    q[2:] = shape

raw = json.dumps(base).encode()
new = sha256(raw).hexdigest()
assert new == 'b7cc9c83f500bce46c108066935a23a17a0a36e5148618ce3fa23498011a6fdb'
(trial / 'base.json').write_bytes(raw)

# 2. Update pinned base hash and multi-arm dict loader in audit/expand verifiers
old_arm_line = b'namespace["arm_records"]={(a,str(b)):v for a,b,v in json.loads((HERE/"arms.json").read_bytes())}'
new_arm_line = (
    b'_arms=defaultdict(list)\n'
    b'for a,b,v in json.loads((HERE/"arms.json").read_bytes()):_arms[(a,str(b))].append(v)\n'
    b'namespace["arm_records"]=_arms'
)
for script in ('schedule_base.py', 'audit_modes.py', 'expand_modes.py'):
    path = trial / script
    data = path.read_bytes()
    assert data.count(old.encode()) == 1, script
    data = data.replace(old.encode(), new.encode())
    if script in ('audit_modes.py', 'expand_modes.py'):
        assert data.count(old_arm_line) == 1, script
        data = data.replace(old_arm_line, new_arm_line)
    path.write_bytes(data)

# 3. Install updated recipe, arms, arm_apply, schedule, and multi-arm audit/expand helpers
for name in ('recipe.json', 'arms.json', 'schedule.json', 'arm_apply.py', 'packed.inc', 'extended.inc'):
    shutil.copy2(here / name, trial / name)
shutil.copy2(here / 'geometry_arms.py', trial.parent / 'geometry_arms.py')

assert sha256((trial / 'schedule.json').read_bytes()).hexdigest() == 'a40a3d6107e88f2ddecfbdf3094c7b9f97132cf57f58fda395be21a89910ee48'
print('PASS applied 1294-node DAG, coup 41/42, 3-level [10,11,78] recipe, 93 dual-arm records, threshold 3.25885319782917')
