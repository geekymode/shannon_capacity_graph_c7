"""Count admissible rows and their box volumes by dynamic programming."""
from collections import Counter
from itertools import product
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError('Enable assertions')
def parse(s):
 if s in ('a','b'):return s
 assert s[0]=='(' and s[-1]==')'
 h=0
 for i,x in enumerate(s[1:-1],2):
  h+=(x=='(')-(x==')')
  if not h:return parse(s[1:i]),parse(s[i:-1])
 raise ValueError(s)
# Rows A,D,N are NNA, NND, DAN
mul=dict(zip((x+y for x in 'ADN' for y in 'ADN'),'NNANNDDAN'))
def solve(t,parts):
 if parts and t==parts[-1]:
  parts.pop()
  return Counter((frozenset(u),len(u)) for u in ('A','D','N','DN','AN','ADN'))
 assert isinstance(t,tuple)
 left=solve(t[0],parts)
 right=solve(t[1],parts)
 out=Counter()
 for (p,a),l in left.items():
  for (q,b),r in right.items():
   out[frozenset(mul[i+j] for i,j in product(p,q)),a*b]+=l*r
 return out
for tree,d in json.loads(Path(sys.argv[1]).read_bytes()).items():
 for label,(cut,words) in d.items():
  m=len(cut)
  parts=list(map(parse,cut))[::-1]
  counts=solve(parse(tree),parts)
  assert not parts and sum(counts.values())==6**m
  good=Counter()
  for (image,volume),n in counts.items():
   if {'X':'A','Y':'D'}[label] not in image:good[volume]+=n
  assert good[1]==(3**(m+1)+(-1)**m)//4
  if m>=8:print(tree,label,sum(good.values()),max(good),good[max(good)],sorted(good.items()))
