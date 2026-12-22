"""Optional search. Run after replay setup, with patched upstream as cwd."""
import sys
from pathlib import Path
trial=Path(sys.argv[3]).resolve()
out=Path(sys.argv[4]).resolve()
out.mkdir(exist_ok=True)
sys.path.insert(0,str(trial))
from schedule_base import *
from functools import cache
import numpy as np
A=3.258852540557
def wt(p):return sum(v*A**(-5*k) for k,v in p.items())
@cache
def child(t):
 e,v=tiles.revised(doc['auxiliary'],frames,t,'YD',private_pair)
 return e,{**{x:sum(wt(p) for p in z) for x,z in v.items()},'*':1}
alpha='ADNXY*'
def get(t,label,parts,rows):
 root=tiles.shape(t,parts)
 rules=doc['auxiliary']['binary']
 @cache
 def expanded(node,b):
  if isinstance(node,int):return (b,)
  left,right=node
  return tuple(u+v for x,y in rules[b] for u in expanded(left,x) for v in expanded(right,y))
 req=[x for b in ('AV' if label=='X' else 'DH') for x in expanded(root,b)]
 def masks(R):
  return [{x:sum(1<<j for j,y in enumerate(R) if (x,y[i]) in child(d)[0]) for x in alpha} for i,d in enumerate(parts)]
 full=(1<<len(req))-1;M=masks(req);B=masks(rows)
 def union(w,m):
  q=0
  for x,f in zip(w,m):q|=f[x]
  return q
 words=[''.join(w) for w in product(alpha,repeat=len(parts)) if union(w,M)==full]
 def val(w):return prod(child(k)[1][x] for k,x in zip(parts,w))
 return words,val
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csc_matrix
box=dict(A='A',D='D',N='N',X='DN',Y='AN');box['*']='ADN'
@cache
def points(w):return [sum(3**i*'ADN'.index(x) for i,x in enumerate(q)) for q in product(*(box[x] for x in w))]
@cache
def cuts(t,n):
 if n==1:return [(t,)]
 if len(t)==1:return []
 l,r=tiles.split(t)
 return [a+b for m in range(1,n) for a in cuts(l,m) for b in cuts(r,n-m)]
def solve(t,label,parts):
 words,val=get(t,label,parts,[])
 if not words:return 0,[]
 I=[points(w) for w in words]
 M=csc_matrix((np.ones(sum(map(len,I))),[i for a in I for i in a],np.cumsum([0]+list(map(len,I)))),shape=(3**len(parts),len(I)))
 v=np.array([val(w) for w in words])
 # remove the constant baseline for cells having legal singleton fillers
 base=np.zeros(M.shape[0])
 for i,x in enumerate(I):
  if len(x)==1:base[x[0]]=v[i]
 delta=v-M.T@base
 take=np.where(delta>1e-15)[0]
 selected=[]
 if len(take):
  r=milp(-1e9*delta[take],integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(M[:,take],0,1),options={'time_limit':1.5,'mip_rel_gap':1e-10,'threads':1})
  if r.x is not None:selected=list(take[r.x>.5])
 occ=set(i for j in selected for i in I[j])
 selected.extend(i for i,x in enumerate(I) if len(x)==1 and x[0] not in occ)
 rows=[words[i] for i in selected]
 return v[selected].sum(),rows
def sub(t):
 if len(t)==1:return set()
 a,b=tiles.split(t);return {t}|sub(a)|sub(b)
targets=sorted(set().union(*(sub(t) for t in plan['private'])),key=lambda t:(len(t),t))
if __name__=='__main__':
 import warnings;warnings.filterwarnings('ignore',message='Unrecognized options')
 lane=int(sys.argv[1]);res={}
 for i,t in enumerate(targets):
  for n in range(2,min(int(sys.argv[2]),len(t))+1):
   for parts in cuts(t,n):
    for label in 'XY':
     if (2*i+'XY'.index(label))%6!=lane:continue
     old=child(t)[1][label]
     score,rows=solve(t,label,parts)
     if score>old+1e-12 and score>res.get(t+label,[0])[0]:
      tiles.check(t,label,parts,rows,doc['auxiliary']['binary'],[{a+b for a,b in child(k)[0]} for k in parts],child(t)[0])
      print('GAIN',i,t,label,n,score-old,flush=True)
      res[t+label]=[score,parts,rows]
      (out/('new%d.json'%lane)).write_text(json.dumps(res))
  print('done',i,flush=True)
