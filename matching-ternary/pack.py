"""Verify disjoint ternary boxes, then install only the new data."""
from pathlib import Path
import sys,json,itertools,hashlib
if not __debug__: raise RuntimeError('Enable assertions')
t=Path(sys.argv[1])
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(t)=='97134afc4610bdf92bd73c7e9547e484ef0e8312fb827704bcfe92d6bd4d360d'
src=Path(__file__).with_name('packings.json')
assert digest(src)=='17fde3e6b72f19038314506059691b8a28ef48383e444bde5cfd639d76322dac'
data=json.loads(src.read_bytes())
box={'A':'A','D':'D','N':'N','X':'DN','Y':'AN','*':'ADN'}
count=rows=0
for tree,entries in data.items():
    for label,(parts,words) in entries.items():
        assert label in ('X','Y') and 2<=len(parts)<=10
        seen=set()
        for word in words:
            assert len(word)==len(parts)
            for cell in itertools.product(*(box[c] for c in word)):
                assert cell not in seen
                seen.add(cell)
        rows+=len(words)
        count+=1
assert (len(data),count,rows)==(22,39,61125)
print('PASS disjoint ternary boxes in 39 packings with 61125 rows')
with t.open('a') as f:
    f.write('\nfor tree,replacements in '+repr(data)+'.items(): TILES.setdefault(tree,{}).update(replacements)\n')
assert digest(t)=='7682531b91da196a10a30e8877a4468810a6250a113955615e21ce9fb1fd53bb'
