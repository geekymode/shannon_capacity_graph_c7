"""Apply only numerical changes to Champagne v14 trial 60."""
from hashlib import sha256
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError("Enable assertions")
p=Path(sys.argv[1])
assert sha256(p.read_bytes()).hexdigest()=='3446dca1a616a82688cde4bf6b710a20f283c411327cf8b606247a3dbeca8d63'
s=json.loads(p.read_bytes())
w=json.loads(Path(__file__).with_name('weights.json').read_bytes())
assert s['numerator']==3258852540449380000000000000000
assert w['numerator']-s['numerator']==3042782500000000000000
for key in ('x','u'):
    assert len(s[key])==len(w[key])==72
    assert all(type(n) is int and 0<n<2*10**30 for n in w[key])
    s[key]=w[key]
s['numerator']=w['numerator']
for group,weights in zip(s['policies'],w['policies'],strict=True):
    assert sum(weights)==10**42
    for item,n in zip(group,weights,strict=True):
        assert type(n) is int and n>0
        if item[1]<0:assert item[0]==n
        item[0]=n
for key,j in [('variants',2),('modes',3)]:
    for item,n in zip(s[key],w[key],strict=True):
        assert type(n) is int and n>0
        item[j]=n
remaining=[[a[0] for a in row] for row in s['policies']]
for h,z,n,words in s['variants']:
    remaining[h][z]-=n
    assert remaining[h][z]>0
raw=(json.dumps(s,indent=2)+'\n').encode()
assert sha256(raw).hexdigest()=='abb12df648d47f15b7b86941a313f0b5bfdd686e4d1c556071a2997c8782c6bf'
p.write_bytes(raw)
print('PASS numerical changes only, marginals normalized, variant residuals positive')
