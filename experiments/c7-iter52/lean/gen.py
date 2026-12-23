import json,sys,pathlib
base=pathlib.Path(sys.argv[1])
d=json.load(open(base/'iter.json'))
s=json.load(open(sys.argv[2]))
assert s['numerator']==325885709172 and s['denominator']==100000000000 and s['yz']==d['yz']==5
codes='*BHVTIGXLJRKYZW'
ids={}; nodes=[]
def tree(t):
 k=(0 if t=='a' else 1,) if isinstance(t,str) else (2,tree(t[0]),tree(t[1]),*t[2:])
 if k not in ids:ids[k]=len(nodes);nodes.append(k)
 return ids[k]
def line(f,*xs):print(*xs,file=f)
with open('data.txt','w')as f:
 for c in 'BNADHV':line(f,0,*d['seed'][c])
 for n in d['public']:
    if isinstance(n[0],int):line(f,1,*n)
    else:line(f,2,*(12+j for p in n for j in p))
 for i,rows in enumerate(d['rows']):
    for j,w in rows:line(f,3,i,j,*map(codes.index,w))
 for r,tab in [(d['start'],d['trees'])]+s['later']:
    for k,ts in enumerate(tab):line(f,4,r,k,*(tree(t) for t in ts))
 for w in d['inner'][0]:line(f,5,*map(codes.index,w))
 line(f,6,*(tree(t) for t in s['forest']))
 for n in nodes:line(f,7,*n)
print(len(nodes))
