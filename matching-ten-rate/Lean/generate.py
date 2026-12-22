from pathlib import Path
import json,sys
P=Path
root=P(sys.argv[1])
data=json.loads((root/'packings.json').read_bytes())
tot=json.loads((root/'schedule-totals.json').read_bytes())
assert tot['threshold']==json.loads((root/'weights.json').read_bytes())['numerator']
def parse(t):
 if t in ('a','b'): return t
 assert t[0]+t[-1]=='()'
 depth=0
 for i,c in enumerate(t[1:-1],2):
  depth+=(c=='(')-(c==')')
  if not depth:return parse(t[1:i]),parse(t[i:-1])
 raise ValueError
def shape(t):
 if stack and stack[-1]==t:
  stack.pop()
  return 'leaf'
 assert type(t)==tuple
 return '(fork '+shape(t[0])+' '+shape(t[1])+')'
out=[P('Core.txt').read_text()]
names=[]
n=0
for t,d in data.items():
 for k,(parts,rows) in d.items():
  stack=[parse(u) for u in reversed(parts)]
  tree=shape(parse(t))
  assert not stack and k in ('X','Y') and all(set(w)<=set('ADNXY*') for w in rows)
  name='pack'+str(len(names))
  names.append(name);n+=len(rows)
  out.append(f'-- {t} {k} on {" ".join(parts)}\ndef {name} : Packing := ⟨{tree}, {int(k=="Y")}, "{" ".join(rows)}"⟩')
out.append('def packs := ['+','.join(names)+']')
g=tot['gains']
assert len(g)==1045 and min(g)>10**23
for i in range(0,len(g),40):
 out.append('def chunk'+str(i)+' : List Nat := '+str(g[i:i+40]))
out.append('def gains := ['+','.join('chunk'+str(i) for i in range(0,len(g),40))+'].flatten')
out.append(f'''
def threshold : Nat := {tot["threshold"]}
theorem improved : threshold > 3258852543492000000000000000000 := by decide
theorem complete : allValid packs = true := by native_decide
theorem exact : ∀ p ∈ packs, (covered p).Perm (legal p) := eachCover complete
theorem noDuplicates : ∀ p ∈ packs, (covered p).Nodup := by
  intro p hp
  exact noOverlap (List.all_eq_true.mp complete p hp)
theorem sizeCheck : packs.length = {len(names)} ∧
    (packs.map (fun p => (words p).length)).sum = {n} := by native_decide
theorem gainCheck : gains.length = 1045 ∧
    gains.min? = some {min(g)} ∧
    gains.all (fun x => decide (10^23 < x)) = true := by decide +kernel
theorem strictMargins : ∀ x ∈ gains, 10^23 < x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp gainCheck.2.2 x hx)
#print axioms legalCount
#print axioms exact
#print axioms strictMargins
''')
sys.set_int_max_str_digits(0)
weights=json.loads((root/'weights.json').read_bytes())
rows=json.loads((root/'tables.json').read_bytes())
out.append(P('Balance.txt').read_text())
for key in ['x','u']:
 out.append(f'def param{key} : Array Nat := #'+str(weights[key]))
for key in ['demand','basis']:
 vals=' '.join(str(int(a,16)) for a in tot[key])
 op='toInt?' if key=='basis' else 'toNat?'
 out.append(f'def {key}Data := ("{vals}".splitOn " ").toArray.map (fun s => s.{op}.get!)')
out.append(f'def totalData := "{int(tot["total"],16)}".toNat?.get!')
chunks=[]
for j in range(0,len(rows),16):
 texts=[]
 for sig,v,needs in rows[j:j+16]:
  fields=[len(sig),int(v,16),*sig]
  for i,m in needs:fields.extend([i,int(m,16)])
  texts.append(' '.join(map(str,fields)))
 chunks.append('block'+str(j))
 out.append(f'def block{j} := '+json.dumps(texts))
out.append('def tableRows := ['+','.join(chunks)+'].flatten')
out.append('''
theorem balanceAndRatios :
    arithmetic tableRows basisData demandData paramx paramu totalData gains = true := by
  native_decide
#print axioms balanceAndRatios
end Seven.Ternary
''')
P('Certificate.lean').write_text('\n'.join(out))
