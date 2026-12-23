"""Ensure both independent verifiers reject a duplicated replacement row."""
import sys,json,tempfile,subprocess
from pathlib import Path
base=Path(__file__).resolve().parent
src=base/'iterated' if (base/'iterated').is_dir() else base.parent/'source/iterated'
d=json.loads((base/'strongest.json').read_bytes())
rows=d['rows'][0]
rows[-1]=rows[-2]
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/'duplicate.json'
    p.write_text(json.dumps(d))
    for f in ('iter_check.py','iter_audit.py'):
        r=subprocess.run([sys.executable,'-I','-B','-S',src/f,p,'325885758539609','100000000000000','51'],text=True,capture_output=True)
        if r.returncode==0 or 'AssertionError' not in r.stderr:
            sys.exit(f+' failed negative control '+r.stdout+r.stderr)
        print(f,'rejected a duplicate row')
