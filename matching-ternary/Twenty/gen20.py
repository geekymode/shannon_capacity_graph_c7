from pathlib import Path
import json
def tree(t):return t if type(t)==str else '(fork '+tree(t[0])+' '+tree(t[1])+')'
s=Path('TwentyCore.txt').read_text()
for name in ['actual','winner5']:
 d=json.load(open(name+'.json'));assert d['left']
 s+=f"\ntheorem {name} : verify "+' '.join(map(tree,d['parts']))+' '+str(d['k'])+' '+str(list(map(tuple,d['rows'])))+f"\n  {d['base']}\n  {d['score']} = true := by native_decide\n#print axioms {name}\n"
Path('Twenty.lean').write_text(s+'\nend Twenty\n')
