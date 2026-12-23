
import numpy as np
from scipy.optimize import root
from scipy.sparse import csr_matrix
s=read(HERE/'schedule.json')
cand,masses=validate({k:v for k,v in s.items() if k!='variants'})
L,sp=tagged_tables(masses)
pol=s['policies']
a=float(os.environ.get("TRATE","3.25885306574392"))
def value(p):return sum(v/(3**(5*k))*(3/a)**(5*k) for k,v in p.items())
P=[]; amounts=[]; rows1=[]; tags={}
def tag(t):return tags.setdefault(t,len(tags))
def req(t,used,w,id):rows1.append((tag(t),[index[z] for z in used],w,id))
def used(b,r,J):return [(v,o) for i,(v,o) in enumerate(zip(b,r)) if i not in J and (v,o) in index]
for h,line in enumerate(pol):
 for i,(n,j,*b) in enumerate(line):
  if j==-1:continue
  P.append((h,i));amounts.append(n/Z)
  for r,p in books[v4.physical(tuple(b),plan['private'])].items():req((h,r[j]),used(b,r,[j]),value(p),len(P)-1)
for m,(h,z,n,W) in enumerate(s['variants']):
 amounts[P.index((h,z))]-=n/Z
 P.append((h,-1-m));amounts.append(n/Z)
 for key,_,needs,poly in split(dict(s,variants=[s['variants'][m]])):
  req(key,needs,value(poly),len(P)-1)
for h,record in enumerate(plan['couplings'],len(pol)):
 j,k,*b=record['query']
 for r,p in books[v4.physical(tuple(b),plan['private'])].items():req((h,1+r[k] if r[j] else 0),used(b,r,[j,k]),value(p),len(P))
def sparse(items,n):
 return csr_matrix(([1.]*sum(map(len,items)),[j for item in items for j in item],np.cumsum([0]+list(map(len,items)))),shape=(len(items),n))
ids,us,vv,pp=zip(*rows1); ids=np.array(ids); A=sparse(us,72); pp=np.array(pp); vv=np.array(vv)
row2=[]
def make(g,D,S,w,der=()):
 if any(t not in tags for t in D):return
 row2.append((g,[tags[t] for t in D],[index[t] for t in S],w,der))
for i,j in v4.LINKS:
 for (S,D),p in right[j].items():
  assert not S;make(i+5,D,[],value(p))
 for (S,D),p in L[i].items():
  for comb in product(*[[(n/Z,(k,o)) for n,jj,k in pol[h]] for h,o in S]):
   make(i,D,[t for n,t in comb],value(p)*prod(n for n,t in comb))
midx={(c,k,l):i for i,(c,k,l,n) in enumerate(s['modes'])}
for i,(_,b,tg) in enumerate(rows.right):
 change=set(masses).intersection(rows.code[i])
 if not change:continue
 c,=change;h,j,slot=local[c]; S,D=layouts(i,set())[0];D=[(policy[q],o) for _,q,o in D]
 val=value(weights[i]);pairs=masses[c]
 for w,_,k in ([(Z,-1,None)] if i==j else pol[policy[h]]):
  subs=[(midx[c,u,l],-val) for u,l in pairs if k==None or u==k]
  make(b,D,[] if i==j else [(k,S[0][2])],val*w/Z,subs)
 for k,l in pairs:
  for seq,_ in layouts(i,set(masses)):make(b,[],[(t,a) for t,(_,_,a) in zip((k,l),seq)],0,[(midx[c,k,l],val)])
groups,Ds,Ss,ww,de=zip(*row2)
groups=np.array(groups);B=sparse(Ds,len(tags));C=sparse(Ss,72);ww=np.array(ww)
E=csr_matrix(([v for d in de for i,v in d],[i for d in de for i,v in d],np.cumsum([0]+list(map(len,de)))),shape=(len(de),len(midx)))
p0=np.array(amounts+[n/Z for c,k,l,n in s['modes']])
z0=np.log(np.array([v/DEN for v in s['x']+s['u']]))
def measure(z,p):
 x,u=z.reshape(2,-1)
 v=vv*np.exp(A@x)
 t=v*np.r_[p[:len(P)],1][pp]
 r=np.bincount(ids,t,minlength=len(tags))
 q=np.exp(B@np.log(np.maximum(r,1e-200))+C@u)
 l=q*(ww+E@p[len(P):])
 m=np.bincount(groups,l)
 score=m[:5]@m[5:]
 adj=np.roll(m,5)[groups]
 b=C.T@(adj*l)
 g=(B.T@(adj*l))/np.maximum(r,1e-200)
 d=A.T@(g[ids]*t)
 grad=np.r_[np.bincount(pp,g[ids]*v)[:-1],E.T@(adj*q)]
 return score,b,d,grad
def eq(z,p):
 sc,b,d,_=measure(z,p)
 return np.r_[np.log(d/b),z[:72]+z[72:]+np.log((b[::2]+b[1::2]).repeat(2)/b)]
if __name__=='__main__':
 print('sizes',len(rows1),len(row2),len(P))
 print('base',measure(z0,p0)[0],np.max(abs(eq(z0,p0))))
 res=root(eq,z0,args=(p0,),tol=1e-11);print('refit',measure(res.x,p0)[0],np.max(abs(res.fun)))
