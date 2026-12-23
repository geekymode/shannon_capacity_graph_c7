"""Reproduce comparison.txt using the same pinned inputs as replay.py."""
import replay,sys,runpy,json,tempfile,hashlib,urllib.request
from pathlib import Path
with tempfile.TemporaryDirectory() as root:
    for name,digest in replay.hashes.items():
        if name=='iter_audit.py':continue
        b=(Path(sys.argv[1])/name).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(replay.url+name,timeout=60).read()
        if hashlib.sha256(b).hexdigest()!=digest:raise ValueError(name)
        (Path(root)/name).write_bytes(b)
    c=runpy.run_path(str(Path(root)/'iter_check.py'))
    d=json.loads((Path(root)/'iter.json').read_bytes())
    p=json.loads((replay.base/'schedule.json').read_bytes())
    p52=json.loads((replay.base.parent/'c7-iter52'/'schedule.json').read_bytes())
    m=c['physical'](d)
    repeat=[[n,t] for n,t in d['later']]
    repeat[-2][0],repeat[-1][0]=1,39
    for name,tables in [('original',d['later']),('repeat',repeat),('iter52',p52['later']),('optimized',p['later'])]:
        for change in (False,True):
            x=dict(d,later=tables,inner=[d['inner'][0],p['forest'] if change else (p52['forest'] if name=='iter52' else d['inner'][1])])
            depth=1+sum(n for n,t in tables)
            w=c['solve'](x,m,p['numerator'],p['denominator'],depth)[0][0]
            u=c['U']
            print(name,depth,'new' if change else 'original','%d.%018d'%(w//u,(w%u)//10**42))
