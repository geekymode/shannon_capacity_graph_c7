"""Reproduce the exact rational claim using the unmodified upstream checks."""
from hashlib import sha256
from pathlib import Path
from types import FunctionType
import sys,json,subprocess
if not __debug__: raise RuntimeError('Enable assertions')
base=Path(__file__).resolve().parent
paths=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else base.parent/'source/iterated'
if len(sys.argv)==1 and (base.parent/'advance6/iterated').is_dir():paths=base.parent/'advance6/iterated'
if len(sys.argv)==1 and (base/'iterated').is_dir():paths=base/'iterated'
digest={'iter_check.py':'14fb2e347f44e28784f96bca1e609a56ac5ae6c97e46ac608c4915b7a1e5661c',
        'iter_audit.py':'034884441368702005b823c6764ab100952f7e59472badb6762caf62875abe26'}
for name,h in digest.items():
    assert sha256((paths/name).read_bytes()).hexdigest()==h
candidate=base/'strongest.json'
assert sha256(candidate.read_bytes()).hexdigest()=='da1de93507a0bbad82be6af8839d72512c7008cbc76dbaf4f8c98c9e83d5b70e'
doc=json.loads(candidate.read_text())
num=325885763677835
den=10**14
for name in digest:
    subprocess.run([sys.executable,'-I','-B','-S',paths/name,candidate,str(num),str(den),'51'],check=True)
sys.path.insert(0,str(paths))
import iter_check as v
mass=v.physical(doc)
# Negative scale reverses the sign and rounds all nonnegative products up.
ceil_neg=FunctionType(v.solve.__code__,dict(v.solve.__globals__,U=-v.U))
for n in (num,num+1):
    lo=v.solve(doc,mass,n,den,51)[0][0]-v.U
    hi=-ceil_neg(doc,mass,n,den,51,False)[0][0]-v.U
    assert lo<=hi and (lo>0 if n==num else hi<0)
    print(n,'excess interval in units of 1e-60',lo,hi)
