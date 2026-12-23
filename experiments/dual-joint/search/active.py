from scipy.optimize import minimize
from scipy.optimize._numdiff import approx_derivative
def optimize(z,p,rounds=6):
 z=z.copy();p=p.copy()
 for step in range(rounds):
  sc,_,_,gr=measure(z,p)
  basis=[];limits=[]
  for i,I in G1.items():
   J=list(I)
   slack=capacity(i)-sum(p[I])
   if type(i)!=int:J+=[-1]
   v=lambda j:p[j] if j>=0 else slack
   gg=lambda j:gr[j] if j>=0 else 0.
   k=max(J,key=v)
   for j in J:
    if j==k or (v(j)<1e-6 and gg(j)<gg(k)+1e-9):continue
    col=np.zeros_like(p)
    if j>=0:col[j]=1
    if k>=0:col[k]=-1
    basis.append(col);limits.append((-max(0,v(j)-1e-14),max(0,v(k)-1e-14)))
  M=np.array(basis).T
  jac=approx_derivative(lambda y:eq(y,p),z)
  def objective(d):
   nonlocal z
   q=p+M@d
   t=root(eq,z,args=(q,),jac=lambda *args:jac,tol=1e-11)
   if np.max(abs(t.fun))>1e-8 or not np.isfinite(t.x).all():return 1e9,d*0
   z=t.x
   val,_,_,g=measure(z,q)
   return (1-val)*1e4,-(M.T@g)*1e4
  mat=np.vstack([M]+[-M[I].sum(0,keepdims=True) for i,I in G1.items() if type(i)!=int])
  rhs=np.maximum(0,np.r_[p,[capacity(i)-sum(p[I]) for i,I in G1.items() if type(i)!=int]]-1e-14)
  idx=np.any(mat<0,axis=1)&(np.count_nonzero(mat,axis=1)>1)
  result=minimize(objective,np.zeros(len(limits)),jac=True,method='SLSQP',bounds=[(max(l,-.05),min(h,.05)) for l,h in limits],constraints=[dict(type='ineq',fun=lambda d:rhs[idx]+mat[idx]@d,jac=lambda d:mat[idx])],options=dict(ftol=1e-12,maxiter=130))
  objective(result.x)
  if result.fun>(1-sc)*1e4+1e-11 or min(p+M@result.x)<-1e-10: return root(eq,z,args=(p,)).x,p
  p=p+M@result.x
  print(step,M.shape,result.message,measure(z,p)[0],np.max(abs(eq(z,p))),min(p),flush=True)
  if measure(z,p)[0]-sc<1e-14:break
 return z,p
