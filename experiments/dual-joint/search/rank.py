from collections import defaultdict
G1=defaultdict(list)
for n,(i,j) in enumerate(P):G1[i].append(n)
for n,(c,k,l,y) in enumerate(s['modes']):G1[c,k].append(n+len(P))
def capacity(i):
 if type(i)==int:return 1.
 c,k=i;return next(n/Z for n,_,u in pol[policy[local[c][0]]] if u==k)
def rank(z,p):
 grad=measure(z,p)[3];best=[]
 for i,I in G1.items():
  room=capacity(i)-sum(p[I]); gg=grad[I]; target=I[gg.argmax()]; delta=-p[I];delta=delta.copy()
  if gg.max()>0 or type(i)==int:delta[gg.argmax()]+=capacity(i)
  best.append((float(gg@delta),str(i),I,gg,p[I],room))
 return sorted(best,reverse=True)
if __name__=='__main__':
 print('scores',sum(b[0] for b in rank(z0,p0)))
 for r in rank(z0,p0)[:8]:print(r)
