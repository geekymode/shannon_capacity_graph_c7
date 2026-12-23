from opt import *
from collections import defaultdict
def valid(t,kind):
 if isinstance(t,str):return True
 if len(t)==2:return kind==0 and valid(t[0],0)and valid(t[1],0)
 return (not any(t[2:])or(kind!=2 and size(t[0])<=11))and valid(t[0],2 if kind==2 else 1)and valid(t[1],2 if kind else 0)
pool=set()
def add(t):
 if t in pool:return
 pool.add(t)
 if type(t)==tuple:add(t[0]);add(t[1])
for _,ts in [(0,d['trees'])]+d['later']:
 for tt in freeze(ts):
    for t in tt:add(t)
for t in forest:add(t)
lib={k:[t for t in pool if valid(t,k)]for k in range(3)}
def edits(t,k=0):
 yield from lib[k]
 if isinstance(t,str):
    for x,y in product('ab',repeat=2):yield x,y,0,0
    return
 a,b=t[:2]
 yield a;yield b
 if not k:yield a,b
 for i,j in product(range(2),repeat=2):yield a,b,i,j
 for h,u in enumerate((a,b)):
    kind=(0 if len(t)==2 else (2 if k==2 else 1))if h==0 else (2 if k else 0)
    for v in edits(u,kind):yield t[:h]+(v,)+t[h+1:]
    if type(u)==tuple:
        if h==0:yield (u[0],(u[1],b)+t[2:])+u[2:]
        else:yield ((a,u[0])+t[2:],u[1])+u[2:]
def objective(i):
 cs=defaultdict(float);vs=list(map(ev,forest))
 for w in words:cs[w[i]]+=prod(v[x]for j,(v,x) in enumerate(zip(vs,w))if i!=j)
 def f(t):
    v=ev(t);return sum(v[k]*x for k,x in cs.items())
 return f
if __name__=='__main__':
 print(len(pool),list(map(len,lib.values())),flush=True)
 for r in range(25):
    old=total(forest)
    for i in range(3):
        f=objective(i);t=forest[i]
        opts={u for u in edits(t) if size(u)<=50 and valid(u,0)}
        forest[i]=max(opts|{t},key=f)
    print(r,total(forest)-1,list(map(size,forest)),flush=True)
    d['inner'][1]=forest;json.dump(d,open('forest.json','w'))
    if total(forest)<=old+1e-14:break
