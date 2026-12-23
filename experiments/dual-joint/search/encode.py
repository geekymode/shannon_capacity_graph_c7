def encode(z,p,num):
 out=deepcopy(s)
 for i,I in G1.items():
  w=[max(10**25,int(p[j]*Z)) for j in I]
  if type(i)==int:
   w[np.argmax(w)]+=Z-sum(w)
   for j in I:
    h,k=P[j]
    if k>=0:out['policies'][h][k][0]=0
   for j,n in zip(I,w):
    h,k=P[j]
    if k<0:
     rec=out['variants'][-1-k];rec[2]=n;k=rec[1]
    out['policies'][h][k][0]+=n
  else:
   c,k=i;budget=next(n for n,_,u in pol[policy[local[c][0]]] if u==k)
   w[np.argmax(w)]-=max(0,sum(w)-budget)
   for j,n in zip(I,w):out['modes'][j-len(P)][3]=n
 out['x'],out['u']=[[int(t*DEN) for t in np.exp(v)] for v in z.reshape(2,-1)]
 out['numerator']=num
 validate({k:v for k,v in out.items() if k!='variants'})
 list(split(out))
 return out
