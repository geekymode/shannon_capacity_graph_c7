"""Exact product-price bound. Trees are nested pairs of zero-based leaf indices."""
from fractions import Fraction
from itertools import product
from math import prod
from collections import defaultdict
cells=dict(A='A',D='D',N='N',X='DN',Y='AN')
cells['*']='ADN'
op=dict(zip(product('ADN',repeat=2),'NNANNDDAN',strict=True))
def bound(tree,target,weights,prices):
    """Return the smallest scale for these prices and its dual objective."""
    forbidden={'X':'A','Y':'D'}[target]
    def visit(node):
        if isinstance(node,int):
            b={c:Fraction(prices[node][c]) for c in 'ADN'}
            assert min(b.values())>0
            values={frozenset(S):Fraction(weights[node][g])/sum(b[c] for c in S)
                    for g,S in cells.items()}
            assert min(values.values())>=0
            return values,b
        left,lc=visit(node[0])
        right,rc=visit(node[1])
        ratios={}; costs=defaultdict(Fraction)
        for P,Q in product(left,right):
            key=frozenset(op[x] for x in product(P,Q))
            ratios[key]=max(ratios.get(key,0),left[P]*right[Q])
        for x,y in product(lc,rc):
            costs[op[x,y]]+=lc[x]*rc[y]
        return ratios,costs
    ratios,costs=visit(tree)
    scale=max(v for S,v in ratios.items() if forbidden not in S)
    return scale,scale*sum(costs[c] for c in costs if c!=forbidden)
if __name__=='__main__':
    # Artificial weights for the four-row example in the paper.
    prices=[dict(A=1,D=2,N=1),dict(A=1,D=1,N=1)]
    weights=[dict(A=1,D=2,N=1,X=1,Y=1),dict(A=Fraction(1,3),D=Fraction(1,3),N=Fraction(1,3),X=Fraction(1,2),Y=Fraction(2,3))]
    for w in weights:w['*']=1
    scale,upper=bound((0,1),'X',weights,prices)
    cover=['D*','NY','AA','AD']
    score=sum(prod(weights[i][g] for i,g in enumerate(u)) for u in cover)
    print(scale,upper,score)
    assert scale==Fraction(1,3) and upper==score==Fraction(10,3)
