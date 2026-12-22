import runpy,json,sys
from pathlib import Path
p=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(p))
ns=runpy.run_path(str(p/'expand_modes.py'))['namespace']
tags=ns['tags']
data=[[[tags.index(t) for t in s],hex(v),[[tags.index(t),hex(a)] for t,a in ns['needs'][s].items() if a]] for s,v in sorted(ns['V'].items())]
(p/'tables.json').write_text(json.dumps(data,separators=(',',':')))
print(len(data),sum(len(x[2]) for x in data))
