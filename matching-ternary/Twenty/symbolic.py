"""Exact fixed-point arithmetic on a model with explicitly specified seed weights."""
import sys,itertools,json,random,math
from functools import cache
from pathlib import Path
Q=10**17
seed=[5169279950159953,7073751510745199,87605691786921300]
def op(i,j):return i if j==2 else 1-j if i==2 else 2
def members(m):return [i for i in range(3) if m>>i&1]
@cache
def geometry(n,k,left):
 def evaluate(x):return op(*x) if n==2 else (op(op(x[0],x[1]),x[2]) if left else op(x[0],op(x[1],x[2])))
 cells=[x for x in itertools.product(range(3),repeat=n) if k>>evaluate(x)&1]
 positions={x:1<<i for i,x in enumerate(cells)}
 cand=[]
 for w in itertools.product(range(1,8),repeat=n):
  pts=list(itertools.product(*map(members,w)))
  if len(pts)>1 and all(x in positions for x in pts):
   cand.append((w,sum(positions[x] for x in pts),pts))
 return cells,cand
def solve(v,k,left=True):
 cells,cand=geometry(len(v),k,left)
 single={x:math.prod(t[1<<i] for t,i in zip(v,x)) for x in cells}
 base=sum(single.values());best={}
 for w,mask,pts in cand:
  delta=math.prod(t[i] for t,i in zip(v,w))-sum(single[x] for x in pts)
  if delta<=0:continue
  # Omit boxes dominated by a partition along one coordinate.
  if any(any(t[a]+t[m^a]>=t[m] for a in range(1,m) if a&m==a) for t,m in zip(v,w)):continue
  best[mask]=(delta,w)
 by=[[] for _ in cells]
 for mask in best:
  for i in range(len(cells)):
   if mask>>i&1:by[i].append(mask)
 @cache
 def opt(free):
  if not free:return 0,()
  bit=free&-free
  high=opt(free^bit)
  for mask in by[bit.bit_length()-1]:
   if free&mask==mask:
    z,u=opt(free^mask)
    if best[mask][0]+z>high[0]:high=best[mask][0]+z,u+(mask,)
  return high
 gain,selected=opt((1<<len(cells))-1)
 used=sum(selected)
 words=[best[m][1] for m in selected]+[tuple(1<<j for j in x) for i,x in enumerate(cells) if not used>>i&1]
 assert sum(math.prod(t[i] for t,i in zip(v,w)) for w in words)==base+gain
 return base+gain,words
@cache
def binary(t):
 if type(t)==str:
  a,d,n=seed
  if t=='b':a,d=d,a
  return (0,a,d,a+d,n,a+n,d+n,Q)
 l,r=t
 v=binary(l),binary(r)
 return (0,)+tuple(max(solve(v,k)[0],v[0][7]*v[1][7] if k==7 else 0) for k in range(1,8))
def tree(n,r,mode):
 if n==1:return r.choice('ab')
 i=n//2 if mode==0 else n-1 if mode==1 else r.randrange(1,n)
 return (tree(i,r,mode),tree(n-i,r,mode))
if __name__=='__main__':
 lane,count=map(int,sys.argv[1:])
 rng=random.Random(lane);peak=0;hits=0
 for j in range(count):
  a,b=sorted(rng.sample(range(1,20),2));sizes=[a,b-a,20-b]
  parts=[tree(n,rng,rng.randrange(3)) for n in sizes]
  v=list(map(binary,parts))
  for left in [True,False]:
   x,y,z=parts
   old=binary(((x,y),z) if left else (x,(y,z)))
   for k in (5,6):
    value,w=solve(v,k,left)
    gain=value-old[k]
    assert gain>=0
    if gain>0:hits+=1
    if gain>peak:
     peak=gain
     Path(f'winner{lane}.json').write_text(json.dumps(dict(parts=parts,left=left,k=k,rows=w,base=old[k],score=value)))
     print('best',j,sizes,k,peak/Q**20,flush=True)
 print('summary',lane,count*4,hits,peak/Q**20)
