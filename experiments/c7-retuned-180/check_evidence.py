"""Consistency checks on the recorded Lean transcripts."""
from pathlib import Path
import re
base=Path(__file__).resolve().parent
log=(base/'final.log').read_text()
def deps(name):
    m=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]+)',log)
    assert m
    return {a.strip().rstrip('✝') for a in m.group(1).split(',')}
std={'propext','Classical.choice','Quot.sound'}
assert deps('Shannon.Partial.capacity_gt')==deps('extract_words')==std
ax=deps('Iter52.unconditional_c7_capacity_gt')
assert ax==deps('seven_cycle_witness') and ax>=std and len(ax-std)==13
assert all('._native.native_decide.ax_' in s for s in ax-std)
assert '325885758539609 / 100000000000000 < Shannon.capacity (SimpleGraph.cycleGraph 7)' in log
assert 'error:' not in log and 'sorryAx' not in log
checks=(base/'checker.log').read_text()
names='Seven.Capacity Seven.Conversion Iter52 Geometry52 Proof52 Families52 Terminal52 Placement52 Rules52 Seed52 Bridge Soundness52 Check52 Words'.split()
assert sorted(names)==sorted(re.findall(r'^replaying (.*)$',checks,re.M))
assert 'error' not in checks.lower()
print('PASS revised theorem, word-set consequence, dependencies and 14 module replays')
