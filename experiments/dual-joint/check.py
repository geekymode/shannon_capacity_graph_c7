"""Check the three exact zero-float recomputations and pinned input digests."""
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
work = Path(sys.argv[1])
trial = work / 'test'
target = 3258853197829170000000000000000
minimum = 723495400956947692977277752
digest = '246d9965c02a09393b8e1f0ca8e9072ab5b4d240038e2ae4dfc24acbc9064afb'
for line in Path(__file__).with_name('SHA256SUMS').read_text().splitlines():
    expected, name = line.split('  ')
    assert sha256((trial / name).read_bytes()).hexdigest() == expected, name
proof = json.loads((trial / 'schedule-totals.json').read_bytes())
schedule = json.loads((trial / 'schedule.json').read_bytes())
parent = Path(__file__).resolve().parents[1] / 'dual-right-arms'
previous = json.loads((parent / 'schedule.json').read_bytes())
assert proof['threshold'] == target == schedule['numerator']
assert target - previous['numerator'] == 380137 * 10**16
for name in ('arms.json', 'recipe.json'):
    assert (trial / name).read_bytes() == (parent / name).read_bytes(), name
assert previous.keys() == schedule.keys()
assert len(schedule['policies']) == 107
assert sum(a != b for a, b in zip(previous['policies'], schedule['policies'], strict=True)) == 41
for a, b in zip(previous['policies'], schedule['policies'], strict=True):
    assert [r[1:] for r in a] == [r[1:] for r in b]
    assert sum(r[0] for r in a) == sum(r[0] for r in b) == 10**42
for key, count, col in [('variants', 59, 2), ('modes', 46, 3)]:
    assert len(schedule[key]) == count
    for old, new in zip(previous[key], schedule[key], strict=True):
        assert old[:col] == new[:col] and old[col+1:] == new[col+1:]
        assert old[col] != new[col]
for key in ('x', 'u'):
    assert len(schedule[key]) == 72
    assert all(a != b for a, b in zip(previous[key], schedule[key], strict=True))
print('PASS exact increment, unchanged geometry inputs and choices, 41 menus, 59 variants, 46 modes')
assert len(proof['demand']) == 72 and len(proof['gains']) == 1045
assert min(proof['gains']) == minimum > 10**23
assert sha256(proof['total'].encode('ascii')).hexdigest() == digest
for name in ('verify', 'audit_modes', 'expand_modes'):
    text = (work / (name + '.log')).read_text()
    assert digest in text and str(minimum) in text and 'PASS' in text, name
print('PASS three exact evaluations, pinned schedule, minimum and total digest')
