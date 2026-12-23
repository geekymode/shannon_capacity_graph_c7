"""Independent checks on the actual data embedded in the Lean theorem."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from pathlib import Path
from collections import defaultdict
import sys

if not __debug__:
    sys.exit("Assertions must be enabled")
records = [tuple(map(int, line.split())) for line in Path("final/data.txt").read_text().splitlines()]
tags = defaultdict(list)
for tag, *fields in records:
    assert 0 <= tag <= 7 and min(fields) >= 0
    tags[tag].append(tuple(fields))
assert [len(tags[j]) for j in range(8)] == [6,475,3582,180,209,18,1,160]

# Bit x records a confusable word. Generate by translating each coordinate on C7.
@cache
def neighborhood(x):
    assert 0 <= x < 7**5
    axes = [[((x//p+d)%7)*p for d in (-1,0,1)] for p in (1,7,49,343,2401)]
    return sum(1 << sum(v) for v in product(*axes))

def leaf(xs):
    used = forbidden = 0
    for x in xs:
        assert not (forbidden >> x & 1), ("conflict",x)
        used |= 1 << x
        forbidden |= neighborhood(x)
    assert used
    return used, forbidden

seed = tags[0]
assert len(seed[1]) == 322 and len(seed[2]+seed[3]) == 45
leaf(seed[1]+seed[2]+seed[3])
width = list(range(12,0,-1))
leaves, parts = {}, {}

@cache
def apart(i,j):
    if i == j or min(i,j)<12 or width[i]!=width[j]:
        return False
    if width[i]==1:
        return not (leaves[i][0] & leaves[j][1])
    return all(apart(a,c) or apart(b,d) for a,b in parts[i] for c,d in parts[j])

for tag,*xs in records:
    i = len(width)
    if tag==1:
        leaves[i] = leaf(xs)
        width.append(1)
    if tag==2:
        assert max(xs)<i and len(xs)%2==0
        parts[i] = list(zip(xs[::2],xs[1::2]))
        shape, = {(width[a],width[b]) for a,b in parts[i]}
        assert all(apart(a,c) or apart(b,d) for (a,b),(c,d) in combinations(parts[i],2))
        width.append(sum(shape))
print("PASS seed and public products", len(width)-12)

# Check row use of the stated private incompatibility relation, whose soundness
# separately requires the Lean proof of the private tree rules.
labels = '*BHVTIGXLJRKYZW'
edges = {frozenset(x) for x in 'BH BV TH TV TI TG IG IH GV IX XV JH KV JG KI JK LH LR LI LV RI RV GL JR KL YH YK YR YZ YW ZH ZV ZK ZR WV'.split()}
def split(x,y):
    return any(frozenset((labels[a], labels[b])) in edges for a,b in zip(x,y,strict=True))
for k in range(11):
    rows = [(p+12,r) for j,p,*r in tags[3] if j==k]
    assert len(rows)==[38, 14, 16, 14, 14, 14, 14, 14, 14, 14, 14][k]
    assert all(width[p]==k+1 and len(r)==(3 if k==0 else 2) and max(r)<15 for p,r in rows)
    assert all(apart(p,q) or split(x,y) for (p,x),(q,y) in combinations(rows,2))
assert all(len(x)==3 and max(x)<15 and any(x) for x in tags[5])
assert all(split(x,y) for x,y in combinations(tags[5],2))
assert [list(dict.fromkeys(x[0] for x in tags[4][j:j+11])) for j in range(0,209,11)] == [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [3], [3], [23], [7], [1], [1]]
print("PASS 180 rows, 153 terminal pairs, 51 rounds")
