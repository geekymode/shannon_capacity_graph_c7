from pathlib import Path
import hashlib,sys,tempfile,subprocess,urllib.request
here=Path(__file__).resolve().parent
url='https://raw.githubusercontent.com/champagnej/c7-matching-9a/c59c1cd47f37592ab201237984a53ed03434d751/iterated/iter.json'
with tempfile.TemporaryDirectory() as tmp:
    source=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(url,timeout=60).read()
    if hashlib.sha256(source).hexdigest()!='9d667e11996c5b85f21221d6644a7f6e9c517f8d2893cb6bb1babf1905e297b9':
        raise ValueError('upstream digest')
    (Path(tmp)/'iter.json').write_bytes(source)
    subprocess.run([sys.executable,here/'gen.py',tmp,here.parent/'schedule.json'],cwd=tmp,check=True)
    if (Path(tmp)/'data.txt').read_bytes()!=(here/'data.txt').read_bytes():raise ValueError('data mismatch')
    print('PASS byte-identical Lean input')
