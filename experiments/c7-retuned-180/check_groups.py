"""Check a supersolution, independently of the numerical search and LP solver."""
import json, sys
from pathlib import Path
from itertools import combinations, product
from fractions import Fraction as F
if not __debug__:sys.exit("Run with assertions")
here=Path(__file__).resolve().parent
root=here if (here/'iterated').is_dir() else here.parent/'source'
sys.path.insert(0,str(root/'iterated'))
import iter_check as v
seed=json.loads((root/'iterated/iter.json').read_bytes())['seed']
data=json.loads((here/"strongest.json").read_bytes())
data['seed']=seed
v.laws()
mass=v.physical(data)
t,vs,q,covers=json.loads((here/'grouped.json').read_bytes())
S=10**12
K=len(vs)
assert K==36 and len(q)==K+1 and len(covers)==K and 32589<t<=32990
z=F(10000,t)**5
assert 367*z<1 and {k:len(a) for k,a in seed.items()}==dict(B=359,H=8,V=8,N=322,A=19,D=26)
def upper(x):return F(x,S)
for c,n in zip('BHVTIGXLJRKYZW',(359,8,8,322,26,26,348,322,348,26,26,26,322,348),strict=True):
    assert n*z<=upper(vs[0][c])
for k in range(1,K+1):
    for bit in (0,1):
        p=(367*z)**k if k==K else (367**k+(-1)**bit*277**k)//2*z**k
        assert p<=upper(q[k][bit])
print('PASS leaf, parity and tail')
# Evaluate actual verifier rules. Since A+D is fixed, its affine extrema
# for the left child occur at the two endpoints. P,Q are bounded by q.
cases=[((),False)]+list(product(product(range(2),repeat=2),(True,False)))
rules=[v.rules(*case) for case in cases]
for k,left in enumerate(vs,1):
    for j,right in enumerate(vs,1):
        out=vs[min(K,k+j)-1]
        for a in (0,q[k][1]):
            u=dict(left,N=q[k][0],A=a,D=q[k][1]-a,P=q[k][0],Q=q[k][1],**{'*':S})
            for rule in rules:
                for c,terms in rule.items():
                    assert sum(u[x]*right[y] for x,y in terms)<=out[c]*S,(k,j,c,terms)
print('PASS all width classes, joins, calls and renewal choices')
groups=[vs[:1],vs[1:3],vs[3:7],vs[7:15],vs[15:]]
boxes=[dict({c:upper(max(w[c] for w in group)) for c in vs[0]},**{'*':F(1)})for group in groups]
for k,rows in enumerate(data['rows'],1):
    for case in product(boxes,repeat=len(rows[0][1])):
        amounts=[F(0),F(0)]
        for i,s in rows:
            w=F(1)
            for c,r in zip(s,case,strict=True):w*=r[c]
            alt={1385:1103,2209:1882}.get(i,i) if s=='VV' else i
            for b in (0,1):
                amounts[b]+=w*max(sum(count*z**degree for (degree,e,o),count in mass[h].items() if int(not e)==b) for h in {i,alt})
        assert all(a<=upper(b) for a,b in zip(amounts,q[k]))
    assert sum(q[k])<S
print('PASS all public rows, largest P+Q cap',max(map(sum,q[1:12]))/S)
for x,w in zip(vs,covers,strict=True):
    assert all(isinstance(y,int) and y>=0 for y in w.values()) and sum(w.values())<S
    for group in w:
        assert set(group)<=x.keys() and all(a+b not in v.full for a,b in combinations(group,2))
    for c,amount in x.items():
        assert 0<=amount<=sum(y for group,y in w.items() if c in group)
print('PASS fractional covers, largest cover',max(sum(w.values()) for w in covers)/S)
print('PASS template ceiling',t/10000)
