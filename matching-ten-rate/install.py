from pathlib import Path
import sys
p=Path(sys.argv[1])
s=p.read_text()
a="""    assert all(sep(x,y) for x,y in combinations(rows,2))
    assert all(sep(x,y) for b in required for x in rows for y in expanded(root,b))"""
b="""    assert separated(rows,rows,edges,True)
    assert all(separated(rows,expanded(root,b),edges) for b in required)"""
assert s.count(a)==1
p.write_text(s.replace(a,b)+'\n'+Path(__file__).with_name('bitcheck.py').read_text())
