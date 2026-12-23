"""Assemble a certificate from pinned inputs and run both unchanged upstream checks."""
import hashlib,json,subprocess,sys,tempfile,urllib.request
from pathlib import Path
base=Path(__file__).resolve().parent
rev='c59c1cd47f37592ab201237984a53ed03434d751'
url='https://raw.githubusercontent.com/champagnej/c7-matching-9a/'+rev+'/iterated/'
hashes={'iter.json':'9d667e11996c5b85f21221d6644a7f6e9c517f8d2893cb6bb1babf1905e297b9',
'iter_check.py':'14fb2e347f44e28784f96bca1e609a56ac5ae6c97e46ac608c4915b7a1e5661c',
'iter_audit.py':'034884441368702005b823c6764ab100952f7e59472badb6762caf62875abe26'}
def main():
    patch=json.loads((base/'schedule.json').read_text())
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        for name,digest in hashes.items():
            if len(sys.argv)>1:
                b=(Path(sys.argv[1])/name).read_bytes()
            else:
                with urllib.request.urlopen(url+name,timeout=60) as f:b=f.read()
            if hashlib.sha256(b).hexdigest()!=digest:raise ValueError('input mismatch '+name)
            (d/name).write_bytes(b)
        data=json.loads((d/'iter.json').read_bytes())
        data['later']=patch['later']
        data['yz']=patch['yz']
        data['inner'][1]=patch['forest']
        if data['start']+sum(n for n,t in data['later'])!=51:raise ValueError('depth')
        (d/'new.json').write_text(json.dumps(data))
        for script in ['iter_check.py','iter_audit.py']:
            subprocess.run([sys.executable,'-I','-B','-S',script,'new.json',
                            str(patch['numerator']),str(patch['denominator']),'51'],cwd=d,check=True)
if __name__=='__main__':main()
