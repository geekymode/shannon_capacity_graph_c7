import sys
from opt import *
import opt
def value(doc,t):
 opt.d["yz"]=doc["yz"]
 opt.z=t**-5;parity.cache_clear()
 opt.pol={i:tuple(sum(n*opt.z**a for (a,e,o),n in M.items()if int(not e)==bit)for bit in (0,1))for i,M in m.items()}
 opt.ev=evaluator(run(doc));opt.words=doc['inner'][0]
 return total(freeze(doc['inner'][1]))-1
def root(doc):
 t=3.258857
 for _ in range(4):
    v=value(doc,t);w=value(doc,t+1e-9)
    t-=v*1e-9/(w-v)
 return t
if __name__=='__main__':
 for f in sys.argv[1:]:
    doc=json.load(open(f));print(f,'%.14f'%root(doc),flush=True)
