"""Run a v14 reader with the two product separation tests evaluated in batches."""
from functools import cache
from pathlib import Path
import runpy,sys

if not __debug__:raise RuntimeError("Enable assertions")

def check(t,a,parts,rows,rules,edges,full):
    assert a in ('X','Y') and rows
    assert all(len(w)==len(parts) and set(w)<=set('ADNXY*') for w in rows)
    root=tiles.shape(t,parts)
    required={b for x,b in full if x==a}|{x for x,b in full if b==a}
    assert required==set('AV' if a=='X' else 'DH')

    # Bit j is set if row j has no separating coordinate against this product.
    all_rows=(1<<len(rows))-1
    @cache
    def misses(i,x):
        return sum(1<<j for j,w in enumerate(rows) if w[i]+x not in edges[i])

    for j,w in enumerate(rows):
        possible=all_rows
        for i,x in enumerate(w):
            possible&=misses(i,x)
        assert possible==1<<j

    # A row misses a binary product exactly when it misses both children.
    # The union covers every expansion of the required neighboring label.
    @cache
    def external(node,label):
        if isinstance(node,int):return misses(node,label)
        left,right=node
        result=0
        for x,y in rules[label]:
            result|=external(left,x)&external(right,y)
        return result
    assert all(external(root,b)==0 for b in required)

if __name__=='__main__':
    sys.argv=sys.argv[1:]
    reader=Path(sys.argv[0]).resolve()
    sys.path.insert(0,str(reader.parent))
    import tiles
    tiles.check=check
    runpy.run_path(str(reader),run_name='__main__')
