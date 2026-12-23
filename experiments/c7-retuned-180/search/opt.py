import sys
from pathlib import Path
parent=Path(__file__).resolve().parents[1]
sys.path.insert(0,str((parent if (parent/'iterated').exists() else parent.parent/'source')/'iterated'))
from functools import cache
from itertools import product,combinations
from math import prod
import iter_check as c,json,random,sys
def freeze(x):return tuple(map(freeze,x)) if type(x)==list else x
d=json.load(open('base.json'))
rate=3.25885749276528
m=c.physical(d)
z=rate**-5
pol={i:tuple(sum(n*z**a for (a,e,o),n in M.items()if int(not e)==bit)for bit in (0,1))for i,M in m.items()}
@cache
def size(t):return 1 if isinstance(t,str) else size(t[0])+size(t[1])
@cache
def parity(k):return ((367*z)**k+(277*z)**k)/2,((367*z)**k-(277*z)**k)/2
def evaluator(q):
 @cache
 def get(t):
    if isinstance(t,str):
        i,g=(len(d['seed'][x])*z for x in ('AD' if t=='a'else'DA'))
        v=322*z
        return 359*z,8*z,v,i,g,v,g,v+i,i,v
    b,h,v,i,g,l,r,j,Y,Z=get(t[0])
    B,H,V,I,G,*_=get(t[1]);k=size(t[0])
    if len(t)==2:u,w=v,i+g;s=a=0
    else:u,w=parity(k);s,a=t[2:]
    p,f=q[k]if s else (u,w)
    o,e=q[k]if a else (u,w)
    y,gz=(p,f)if s and k>d['yz'] else (u,w)
    return b*B+h*(I+G)+w*H,h*V+u*H,v*V+f*G+e*I,i*V+p*G,g*V+o*I,l*V+f*G,r*V+I,j*V+G,Y*V+y*G,Z*V+gz*G
 def vec(t):
    b,h,v,i,g,l,r,j,y,z=get(t)
    return dict(B=b,H=h,V=h,T=v,I=i,G=g,L=l,R=r,K=r,X=l+r,J=j,Y=y,Z=z,W=z+r,**{'*':1})
 return vec
def run(d):
 q={i:parity(i)for i in range(1,12)}
 for n,T in [(d['start'],d['trees'])]+d['later']:
    T=freeze(T)
    for _ in range(n):
        ev=evaluator(q);out={}
        for k,(ts,rows) in enumerate(zip(T,d['rows']),1):
            keys=list(map(ev,ts));a=b=0.
            for u,w in rows:
                f=prod(v[x]for v,x in zip(keys,w))
                a+=pol[u][0]*f;b+=pol[u][1]*f
            out[k]=a,b
        q=out
 return q
q=run(d);ev=evaluator(q)
words,forest=d['inner'];forest=list(freeze(forest))
def total(f):
 vs=list(map(ev,f))
 return sum(prod(k[a] for k,a in zip(vs,w))for w in words)
if __name__=='__main__':print(total(forest)-1)
