"""Check the three exact zero-float recomputations and pinned input digests."""
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
work = Path(sys.argv[1])
trial = work / 'test'
target = 3258853194027800000000000000000
minimum = 20672067980635805391089664
digest = '423ab61842d440c39f7b1aaf7634bd86387e833e9bd836cc45d064e466aa7c00'
for line in Path(__file__).with_name('SHA256SUMS').read_text().splitlines():
    expected, name = line.split('  ')
    assert sha256((trial / name).read_bytes()).hexdigest() == expected, name
proof = json.loads((trial / 'schedule-totals.json').read_bytes())
assert proof['threshold'] == target == json.loads((trial / 'schedule.json').read_bytes())['numerator']
assert len(proof['demand']) == 72 and len(proof['gains']) == 1045
assert min(proof['gains']) == minimum > 10**23
assert sha256(proof['total'].encode('ascii')).hexdigest() == digest
for name in ('verify', 'audit_modes', 'expand_modes'):
    text = (work / (name + '.log')).read_text()
    assert digest in text and str(minimum) in text and 'PASS' in text, name
print('PASS three exact evaluations, pinned schedule, minimum and total digest')
