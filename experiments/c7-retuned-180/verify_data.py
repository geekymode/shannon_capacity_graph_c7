"""Decode the embedded text data independently and compare to every JSON field."""
import json
from pathlib import Path
import sys
if not __debug__:sys.exit("Enable Python assertions.")
p=Path(__file__).resolve().parent
doc=json.loads((p/'strongest.json').read_bytes())
lines=[list(map(int,line.split())) for line in (p/'final/data.txt').read_text().splitlines()]
def tagged(i):return [x[1:] for x in lines if x[0]==i]
assert all(0<=line[0]<=7 and min(line)>=0 for line in lines)
assert [len(tagged(i)) for i in range(8)]==[6,475,3582,180,209,18,1,160]
assert [doc['seed'][k] for k in 'BNADHV']==tagged(0)
pub=[]
for line in lines:
    if line[0]==1:pub.append(line[1:])
    if line[0]==2:
        assert len(line)%2
        pub.append([[a-12,b-12] for a,b in zip(line[1::2],line[2::2])])
assert doc['public']==pub
alphabet='*BHVTIGXLJRKYZW'
def label(s):return ''.join(alphabet[i] for i in s)
rows=[[] for _ in range(11)]
for k,j,*s in tagged(3):rows[k].append([j,label(s)])
assert rows==doc['rows']
trees=[]
for entry in tagged(7):
    if entry in ([0],[1]):trees.append('ab'[entry[0]])
    else:
        kind,x,y,*bits=entry
        assert kind==2 and len(bits) in (0,2) and all(b in (0,1) for b in bits)
        trees.append([trees[x],trees[y],*bits])
assert doc['inner']==[[label(s)for s in tagged(5)],[trees[i] for i in tagged(6)[0]]]
blocks=[]
for j in range(0,209,11):
    block=tagged(4)[j:j+11]
    reps=block[0][0]
    assert all(x[:2]==[reps,k] for k,x in enumerate(block))
    blocks.append([reps,[[trees[i] for i in row[2:]]for row in block]])
assert blocks==[[doc['start'],doc['trees']],*doc['later']]
assert sum(n for n,t in blocks)==51 and doc['yz']==5
assert set(doc)=={'seed','public','rows','trees','start','later','inner','yz'}
print('PASS decoded all',len(lines),'records matching all eight fields of strongest.json')
print('round multiplicities',[n for n,t in blocks])
