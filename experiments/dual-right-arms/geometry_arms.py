"""Supplement to trial60 geometry supporting 1-arm (L1) and up to 4-len(edits) right-branch arms (L2)
within the exact same 4-region / 24,020-letter allocation. Run via python3 -B geometry_arms.py."""
import sys,json,runpy
from collections import defaultdict
from pathlib import Path
from itertools import combinations,product
from functools import cache
assert __debug__
root=Path.cwd()
sys.path.insert(0,str(root))
from verify import SEED
sys.path.insert(0,str(root/'test'))
g=runpy.run_path('test/geometry.py')
nodes,shape,gap,table,hood=[g[x] for x in ('nodes','shape','gap','table','hood')]
layers=json.loads(Path('test/recipe.json').read_bytes())
joins=json.loads(Path('test/joins.json').read_bytes())
assert joins=={'10':[7,3,0,1],'11':[8,3,0,1]}
assert list(map(len,layers))==[10,11,78]
standard=dict(B='BB HD VA DV AH',N='NN AA AD DA DD',H='HN NV',V='VN NH',A='AN ND',D='DN NA')
extended=dict(I='IN PD',X='XN QD *A',L='LN QD',R='RN *A',T='TN QD AA DA',J='JN *D',K='KN *A')
outer=dict(standard,X='XN AD DD *A',Y='YN AA DA *D',J='JN *D',K='KN *A')
for c in 'FWZ':outer[c]=outer['N']
tables={}
for length in (10,11):
 L={**table(length-3),'*':3-length}
 R={c.translate(str.maketrans('ADHVXYJK','DAVHYXKJ')):v for c,v in table(3).items()}
 T=tables[length]={}
 for k,terms in outer.items():
  T[k]=len(nodes)
  nodes.append([(L[i],R[j]) for i,j in terms.split()])
  assert shape(T[k])==length
 print('join',length,'undirected edges',sum(gap(a,b) for a,b in combinations(T.values(),2)))
def symmetric(keys):return set(keys)|{k[::-1] for k in keys}
base=symmetric('BH BV NH NV NA ND AD AH DV'.split())
required=base|symmetric('IH IX XV IT ID TH TV TD JH KV JD KI JK LH LR LI LV RI RV'.split())
for mirror in [False,True]:
 seed=dict(zip('BNDAOVH' if mirror else 'BNADOHV',SEED,strict=True))
 seed.update(I=seed['A'],X=seed['N']+seed['D'],L=seed['N'],R=seed['D'],T=seed['N'],J=seed['N']+seed['A'],K=seed['D'])
 for a in set(''.join(required)):
  assert len(set(seed[a]))==len(seed[a])
  assert all(hood(x).intersection(seed[a])=={x} for x in seed[a])
 for a,b in required:assert all(hood(x).isdisjoint(seed[b]) for x in seed[a]),(a,b)
for rules,edges in [(standard,base),({**standard,**extended},required)]:
 left=edges|symmetric(['PQ','QN'])
 def ok(x,y):return x[0]+y[0] in left or x[1]+y[1] in base
 for terms in rules.values():assert all(ok(x,y) for x,y in combinations(terms.split(),2))
 for a,b in edges:assert all(ok(x,y) for x,y in product(rules[a].split(),rules[b].split())),(a,b)
print('PASS physical leaves, ordinary and extended induction assuming PQ and QN')
@cache
def width(s):
 if s in ('a','b'):return 1,()
 assert s[0]=='(' and s[-1]==')'
 depth=0
 for i,ch in enumerate(s[1:-1],2):
  depth+=(ch=='(')-(ch==')')
  if depth==0:break
 n,path=width(s[1:i])
 return n+width(s[i:-1])[0],(n,*path)
alias=dict(zip('ABDFHNVWXZJKLR','IBDTHTVTXTJKLR'))
previous=set()
program=defaultdict(list)
for level,key,changes in json.loads(Path('test/arms.json').read_bytes()):
 program[(level,tuple(key) if level==2 else (key,))].append(changes)
assert sum(map(len,program.values()))==93
checks=adaptations=0
left_edges=required|symmetric(['PQ','QN'])
mid_edges=base|symmetric(['PQ','QN'])
def valid(x,y):
 return x[0]+y[0] in left_edges or x[1]+y[1] in mid_edges or x[2]+y[2] in base
def children(tree):
 assert tree[0]=='('
 l=tree[1:-1]
 for i in range(1,len(l)):
  if l[:i].count('(')==l[:i].count(')'):return l[:i],l[i:]
splitters={'A':('AN ND','AN PD'),'D':('DN NA','DN PA')}
arm_rules={**standard,**extended,'T':'TN QD AA DA'}

for level,batch in enumerate(layers):
 keys=set(); comparisons=0; spans=[]
 for key,dims,words,edits in batch:
  k=tuple(key) if level==2 else (key,)
  assert k not in keys
  keys.add(k)
  visible=[x for x in dims if x<=18]
  assert visible==[x for x in k if x<=18]
  assert k==tuple(dims) or len(visible)==1
  assert 1<=len(visible) and len(dims)<=4 and len(edits)<=(0,2,3)[level]
  changed={i for i,t,u in edits}
  assert [i for i,t,u in edits]==sorted(changed)
  sizes={}
  for i,t,u in edits:
   assert dims[i]>18
   sz,path=width(t)
   assert len(set(u))==len(u) and set(u)<=set(path) and all((m,) in previous for m in u)
   sizes[i]=sz
  for i,z in enumerate(dims):
   if z>18 and i not in changed:sizes[i]=width(g['base']['private'][z-19])[0]
  assert max(sizes.values())<=15 and sum(sizes.values())<=40
  spans.append(sum(sizes.values()))
  def separate(i,z,a,b):
   if '*' in (a,b):return False
   if i in changed:return alias[a]+alias[b] in required
   tab=tables[z] if z in tables else table(z)
   if 'L' in (a,b) or 'R' in (a,b):
    assert z>18
    if {a,b} in ({'L','H'},{'L','R'}):return True
    a,b=['X' if x in 'LR' else x for x in (a,b)]
   return gap(tab[a],tab[b])
  assert sum(sizes.values())<=(34,35,40)[level]
  instructions=program.pop((level,k),[])
  chunks_by_col={}
  if instructions:
   assert (level==1 and len(instructions)<=1) or (level==2 and len(edits)+len(instructions)<=4)
   assert len({ins[0] for ins in instructions})==len(instructions)
   for col,pr,delta in instructions:
    assert col in changed and (pr,) in previous
    tree=next(t for i,t,u in edits if i==col)
    a,r=children(tree)
    m,n=children(r)
    assert width(m)[0]==pr and width(a)[0]+pr+width(n)[0]==width(tree)[0]
    A=set(map(tuple,delta))
    assert len(delta)==len(A)
    chunks=[]
    for j,word in enumerate(words):
     if word[col]=='*':
      chunks.append(['***'])
      continue
     pieces=[]
     for b,(x,y) in enumerate(arm_rules[alias[word[col]]].split()):
      arms={c for c in 'AD' if (j,b,c) in A}
      assert not arms or y=='N' or arms=={y}
      for c in arms:A.remove((j,b,c))
      if y in splitters:
       variants=splitters[y][int(y in arms)].split()
      elif y=='N':
       variants=['NN']+(['QA'] if 'D' in arms else ['AA','DA'])+(['QD'] if 'A' in arms else ['AD','DD'])
      else:
       variants=standard[y].split()
      pieces.extend(x+t for t in variants)
     assert all(valid(x,y) for x,y in combinations(pieces,2))
     chunks.append(pieces)
    assert not A
    chunks_by_col[col]=chunks
    adaptations+=len(delta)

  # Joint separation check across ALL columns (using exact post-arm 3-factor chunks on EVERY armed column!)
  for i,j in combinations(range(len(words)),2):
   # First verify non-armed separation, then fall back to exact armed-column chunk checks
   sep_other=any(separate(t,z,words[i][t],words[j][t]) for t,z in enumerate(dims) if t not in chunks_by_col)
   if not sep_other:
    ok_arm=False
    for col,chunks in chunks_by_col.items():
     if all(valid(x,y) for x,y in product(chunks[i],chunks[j])):
      checks+=len(chunks[i])*len(chunks[j])
      ok_arm=True
      break
    assert ok_arm,(level,k,i,j)
   comparisons+=1
 print('PASS stage',level,len(keys),'lists',comparisons,'row pairs, maximum private span',max(spans))
 previous=keys

assert not program
print('PASS right subtree comparisons',checks,'changes',adaptations)
places=[]
for a in range(8):
 for i in range(4):
  start=2100+5*137*(4*a+i)
  places.extend(range(start,start+5*35))
  for j in range(3):
   t=start+5*(35+34*j)
   places.extend(range(t,t+5*34))
assert places==list(range(2100,24020))
assert 7**3000<2**8704
print('PASS allocation arithmetic, 24020 letters and 8704 radix bits, matching proof review open')
