import verify_c9a_v2 as v
import inspect,pickle,json
from decimal import Decimal as D,getcontext
import numpy as np
from verify_c9a_v2 import *
getcontext().prec=65
rate,layout,tables,anc,blk=pickle.load(open('raw.pkl','rb'))
count=Counting(rate)
def Fraction(a=0,b=1):return D(a)/D(b)
def lower_grid(x):return x
@dataclass(frozen=True)
class Mass:
 value:D=D(0)
 counts:tuple=(D(0),)*9
 exec(inspect.cleandoc("x\n"+inspect.getsource(v.Mass.__add__))[2:])
 exec(inspect.cleandoc("x\n"+inspect.getsource(v.Mass.__mul__))[2:])
 def quarter(self):
  f=self.value.sqrt().sqrt()/self.value
  return Mass(self.value*f,tuple(x*f/4 for x in self.counts))
src=inspect.getsource(v.check_anchors)
src=src.replace('require(0 < z < grouped[()].value, "unmarked target surplus")','slack=grouped[()].value-z; residual=[]').replace('for _, group, batch in contributions:', 'for _,group,batch in contributions:\n        residual.append(group.value/prod(support[k] for k in batch)-1)').replace('group.value >= prod','group.value > 0 or group.value >= prod')
src=src[:src.index('    require(\n        all(0 < demand')]+'''    return residual+[scale*gamma[k]/demand[k-1]-1 for k in ANCHOR_WIDTHS],slack
'''
exec(src)
def test(x):
 layout['prices']=[int(i) for i in x[:9]]
 for a,b in zip(layout['left'],x[9:]):a[0]=int(b)
 return check_anchors(layout,tables,anc,blk,count)
x=layout['prices']+[a[0] for a in layout['left']]
for j in range(4):
 r,z=test(x)
 print(j,[round(float(a)*1e15,5) for a in r],z,flush=True)
 if min(r)>0 and z>0:break
 step=D('1e-21')
 jac=[]
 for k in range(18):
  xx=x.copy();xx[k]=int(x[k]*(1+step))
  rr,_=test(xx)
  jac.append([float((a-b)/step) for a,b in zip(rr,r)])
 dx=np.linalg.solve(np.array(jac).T,[float(D('1e-32')-a) for a in r])
 x=[int(a*(1+D(str(b)))) for a,b in zip(x,dx)]
print(v.check_anchors(layout,tables,anc,blk,count))
json.dump(layout,open('retuned.json','w'),separators=(',',':'))
