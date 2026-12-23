"""Optional numerical discovery. Run in the anc directory of the dual-right-arms replay."""
import sys, runpy, os
from pathlib import Path
home = Path(__file__).resolve().parent
target_file = Path('deeper.json')
if target_file.exists():
    raise FileExistsError(target_file)
sys.path.insert(0,str(Path('test').resolve()))
globals().update({k:v for k,v in runpy.run_path('test/verify.py').items() if not k.startswith('__')})
def load_tool(name):
    return (home / (name+'.py')).read_text().split('if __name__')[0]
def build(rate, use_alt=False):
    os.environ['TRATE']=rate
    script=load_tool('joint')
    if use_alt:
        script=script.replace("s=read(HERE/'schedule.json')","s=alternative")
    exec(script,globals())
build('3.2588531940278')
for name in ['rank','encode','active']:exec(load_tool(name),globals())
z=root(eq,z0,args=(p0,),tol=1e-11).x
print("BASE",measure(z,p0)[0],max(abs(eq(z0,p0))))
print("modes",[(v,i) for v,i,*_ in rank(z,p0) if i.startswith('(')][:5])
zz,p=optimize(z,p0,40)
score=measure(zz,p)[0]
print('modes score',score)
num=s['numerator']+max(1,int((score-1-2e-12)/102*1e14))*10**16
saved_p=p
build(str(num/10**30))
p=saved_p
zz=root(eq,zz,args=(p,),tol=1e-11).x
print('candidate',num,measure(zz,p)[0])
assert measure(zz,p)[0]>1+1e-12
Path('deeper.json').write_text(json.dumps(encode(zz,p,num),indent=2)+'\n')
