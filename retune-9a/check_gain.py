from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import json
import verify_c9a_v2 as v
digest=lambda p:sha256(Path(p).read_bytes()).hexdigest()
v.require(digest(v.__file__)=='3bf59186d05a673a77b8f9530e0aec08e5d9ad252c4b39c2f8d633d9acd6ce30','checker')
rate='3.2588494081150236867'
old=v.read_pinned_json('layout_v2.json')
new=json.loads(Path('retuned.json').read_text())
v.require({k for k in old.keys()|new.keys() if old.get(k)!=new.get(k)}=={'left','prices'},'structure')
v.require([x[1:] for x in new['left']]==[x[1:] for x in old['left']],'support')
v.require(Fraction(rate)-Fraction(v.LOWER_STR)==Fraction(867,10**19),'gain')
print('gain',Fraction(867,10**19),'layout',digest('retuned.json'))
# Keep all tests and the original checker. Substitute only the target and the two lists.
v.LOWER_STR=rate
read=v.read_pinned_json
v.read_pinned_json=lambda name:new if name=='layout_v2.json' else read(name)
v.main()
