"""Reassign private factors and apply the numerical refit to v14 trial 60."""
from hashlib import sha256
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError("Enable assertions")
p=Path(sys.argv[1])
assert sha256(p.read_bytes()).hexdigest()=='3446dca1a616a82688cde4bf6b710a20f283c411327cf8b606247a3dbeca8d63'
s=json.loads(p.read_bytes())
w=json.loads(Path(__file__).with_name('weights.json').read_bytes())
assert s['numerator']==3258852540449380000000000000000
assert w['numerator']-s['numerator']==3024237*10**15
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
# The same product words must follow each changed request in both inputs.
placements={
    (20,22,3,21):(27,24,3,21),
    (19,22,4,21):(27,22,4,21),
    (2,7,29,21):(2,7,29,23),
    (3,6,24,21):(3,6,29,21),
    (6,8,2,25):(6,8,2,23),
    (6,9,2,25):(6,9,2,23),
    (7,9,1,25):(7,9,1,23),
}
def move(row,start):
    old=tuple(row[start:])
    if old not in placements:return False
    new=placements[old]
    assert all(a==b or 19<=a<=48 and 19<=b<=48 for a,b in zip(old,new,strict=True))
    row[start:]=new
    return True

base=p.with_name('base.json')
before='c678b5f20d1df7fb5b68497ec36bde7343bc787ae94c5a13f607d76dd989cd03'
after='9e12f9cdae16033f283e30d92a84dae4ca3f5a2cf030805371273ce3b04e5936'
assert sha256(base.read_bytes()).hexdigest()==before
b=json.loads(base.read_bytes())
for plan in (b,s):
    moved=[(h,j) for h,group in enumerate(plan['policies']) for j,row in enumerate(group) if move(row,2)]
    assert moved==[(40,0),(42,0)]
paired=[i for i,r in enumerate(b['couplings']) if move(r['query'],2)]
assert paired==[7,13,27,32,33,39,40]
lists=sum(move(shape,0) for shape,words in b['custom'])
assert lists==len(placements)
base_raw=json.dumps(b).encode()
assert sha256(base_raw).hexdigest()==after
raw=(json.dumps(s,indent=2)+'\n').encode()
assert sha256(raw).hexdigest()=='e94405caaa94d35c8c1b4b5f6dbe82977a172654ac19a64c19623c69dc90324b'
# Repin the three readers to the exact revised base. Keep all their tests.
for name in ('schedule_base.py','audit_modes.py','expand_modes.py'):
    reader=p.with_name(name)
    src=reader.read_bytes()
    assert src.count(before.encode())==1
    reader.write_bytes(src.replace(before.encode(),after.encode()))
base.write_bytes(base_raw)
p.write_bytes(raw)
print('PASS seven list placements, two ordinary and seven paired requests, normalized marginals, positive residuals')
