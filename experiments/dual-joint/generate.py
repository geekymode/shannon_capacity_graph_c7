"""Emit a Lean 4 check of the supplied signature table, margins, and strict cutoffs."""
import json
from pathlib import Path
import sys

sys.set_int_max_str_digits(0)
trial = Path(sys.argv[1])
shared = Path(__file__).resolve().parents[2] / 'matching-ten-rate' / 'Lean'
load = lambda name: json.loads((trial / name).read_bytes())
proof = load('schedule-totals.json')
weights = load('schedule.json')
rows = load('tables.json')
assert proof['threshold'] == weights['numerator'] == 3258853197829170000000000000000
gains = proof['gains']
assert len(gains) == len(rows) == 1045 and min(gains) > 10**23
out = ['import Std', 'namespace Seven.DualRightArms', 'set_option maxRecDepth 8192',
       'set_option maxHeartbeats 4000000', (shared / 'Balance.txt').read_text()]
for i in range(0, len(gains), 40):
    out.append(f'def gain{i} : List Nat := {gains[i:i+40]}')
chunks = ','.join(f'gain{i}' for i in range(0, len(gains), 40))
out.append(f'def gains := [{chunks}].flatten')
out.append(f'''def threshold : Nat := {proof["threshold"]}

theorem exactIncrement :
    threshold = 325885319782917 * 10^16 ∧
    threshold = 3258853194027800000000000000000 + 380137 * 10^16 := by decide +kernel

theorem beatsChampagne :
    threshold > 3258853060280010000000000000000 := by decide +kernel

theorem beatsRightRefit :
    threshold > 3258853065743920000000000000000 := by decide +kernel

theorem beatsPrevious :
    threshold > 3258853194027800000000000000000 := by decide +kernel

theorem margins : gains.length = 1045 ∧ gains.min? = some {min(gains)} ∧
    gains.all (fun x => decide (10^23 < x)) = true := by decide +kernel

theorem strictMargins : ∀ x ∈ gains, 10^23 < x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp margins.2.2 x hx)
''')
for key in ['x', 'u']:
    out.append(f'def param{key} : Array Nat := #{weights[key]}')
for key, op in [('basis', 'toInt?'), ('demand', 'toNat?')]:
    vals = ' '.join(str(int(a, 16)) for a in proof[key])
    out.append(f'def {key}Data := ("{vals}".splitOn " ").toArray.map (fun s => s.{op}.get!)')
out.append(f'def totalData := "{int(proof["total"],16)}".toNat?.get!')
blocks = []
for start in range(0, len(rows), 16):
    texts = []
    for signature, value, needs in rows[start:start + 16]:
        fields = [len(signature), int(value, 16), *signature]
        for i, amount in needs:
            fields.extend([i, int(amount, 16)])
        texts.append(' '.join(map(str, fields)))
    blocks.append(f'block{start}')
    out.append(f'def block{start} := ' + json.dumps(texts))
out.append('def tableRows := [' + ','.join(blocks) + '].flatten')
out.append('''
theorem balanceAndRatios :
    arithmetic tableRows basisData demandData paramx paramu totalData gains = true := by
  native_decide

#print axioms exactIncrement
#print axioms beatsChampagne
#print axioms beatsRightRefit
#print axioms beatsPrevious
#print axioms strictMargins
#print axioms balanceAndRatios
end Seven.DualRightArms
''')
Path('Certificate.lean').write_text('\n'.join(out))
