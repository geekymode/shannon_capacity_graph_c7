"""Check front-loaded action probabilities and omissions for these specific inputs."""
from collections import Counter
from pathlib import Path
import json,sys
if not __debug__: raise RuntimeError('Enable assertions')
d=Path(sys.argv[1])
s=json.loads((d/'schedule.json').read_bytes())
b=json.loads((d/'base.json').read_bytes())
assert b['closed']==[[2,29,20,2,21],[2,24,27,3,21]]
assert s['policies'][39]==[[10**42,*b['closed'][0]]]
active=Counter()
same=[]
masks=0
for h,z,n,W in s['variants']:
    _,j,*ks=s['policies'][h][z]
    assert len(ks)==3 and 0<=j<3
    active[h,z]+=n
    parents=[i for i in range(3) if i!=j]
    repeated=ks[parents[0]]==ks[parents[1]]
    if repeated:same.append((h,z))
    for w in W:
        assert len(w)==3 and w[j]!='*'
        if '*' in w:
            masks+=1
            assert not repeated
        # Retained ranks under the original full-template convention.
        full=[(ks[i],1+sum(ks[k]==ks[i] for k in parents if k<i)) for i in parents if w[i]!='*']
        assert len(full)==len(set(full))
assert same==[(83,27)] and masks==102
for h,menu in enumerate(s['policies']):
    ordinary=[a[0]-active[h,z] for z,a in enumerate(menu)]
    assert min(ordinary)>0
    assert sum(ordinary)+sum(n for g,z,n,w in s['variants'] if g==h)==10**42
print('PASS full-template ranks, 102 masked words, no omission with repeated parent pool')
print('PASS shared-list identity and all 107 policy probability budgets')
