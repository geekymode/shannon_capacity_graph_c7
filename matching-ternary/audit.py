"""Usage: python3 audit.py path/to/packings.json"""
import sys,json,itertools,collections,hashlib
from pathlib import Path
path=Path(sys.argv[1])
if not __debug__:raise RuntimeError('Enable Python assertions')
raw=path.read_bytes()
print(hashlib.sha256(raw).hexdigest())
T=json.loads(raw)
cells=dict(A='A',D='D',N='N',X='DN',Y='AN')
cells['*']='ADN'
def firstcuts(W):
    return [(i,c) for i,col in enumerate(zip(*W, strict=True)) for c in 'ADN'
            if all(c not in cells[x] or cells[x]==c for x in col)]
def slicing(W):
    if len(W)<=1:return True
    for i,c in firstcuts(W):
        L=[w for w in W if w[i]==c]
        R=[w for w in W if w[i]!=c]
        if L and R:return slicing(L) and slicing(R)
    return False
def parse(t):
    if t in ('a','b'):return t
    assert t.startswith('(') and t.endswith(')')
    level=0
    for i,c in enumerate(t[1:-1],2):
        level+=(c=='(')-(c==')')
        if level==0:return (parse(t[1:i]),parse(t[i:-1]))
    raise ValueError(t)
def parent(a,b):
    if b=='N':return a
    if a=='N':return {'A':'D','D':'A'}[b]
    return 'N'
def collapse(tree,parts,word):
    it=iter(zip(parts,word,strict=True))
    seq=list(it)[::-1]
    def read(node):
        if seq and node==seq[-1][0]:return seq.pop()[1]
        assert isinstance(node,tuple)
        return parent(read(node[0]),read(node[1]))
    result=read(tree)
    assert not seq
    return result
stats=collections.Counter()
for tree,tables in T.items():
    for label,(parts,W) in tables.items():
        m=len(parts);occ=set()
        for w in W:
            assert len(w)==m
            for z in itertools.product(*(cells[a] for a in w)):
                assert z not in occ
                occ.add(z)
        cut=list(map(parse,parts))
        root=parse(tree)
        forbid={'X':'A','Y':'D'}[label]
        legal={z for z in itertools.product('ADN',repeat=m) if collapse(root,cut,z)!=forbid}
        assert occ==legal and 4*len(occ)==3**(m+1)+(-1)**m
        r=[1,len(W),len(occ),3**m,int(not firstcuts(W)),int(not slicing(W))]
        stats[m]=[i+j for i,j in zip(stats.get(m,[0]*6),r)]
        if m==7:print(tree,label,r)
print(dict(sorted(stats.items())))
print([sum(col) for col in zip(*stats.values())])
