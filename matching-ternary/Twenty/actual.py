from symbolic import *
def parse(t):
 if len(t)==1:return t
 depth=0
 for i,c in enumerate(t[1:-1],2):
  depth+=(c=='(')-(c==')')
  if not depth:return parse(t[1:i]),parse(t[i:-1])
raw=json.load(open('trees.json'))
count=hits=0
peak=-1
for i,x in enumerate(raw,19):
 for j,y in enumerate(raw,19):
  if (len(x)+len(y)+4)//3!=20:continue
  a,b=parse(x),parse(y)
  for left,parts in [(True,(*a,b)),(False,(a,*b))]:
   for k in (5,6):
    count+=1
    old=binary((a,b))[k]
    sc,ws=solve(list(map(binary,parts)),k,left)
    assert sc>=old
    if sc>old:
     hits+=1
     print(i,j,left,k,(sc-old)/Q**20)
     if sc-old>peak:
      peak=sc-old
      Path('actual.json').write_text(json.dumps(dict(pair=[i,j],parts=parts,left=left,k=k,rows=ws,base=old,score=sc)))
print('total',count,hits,peak/Q**20)
