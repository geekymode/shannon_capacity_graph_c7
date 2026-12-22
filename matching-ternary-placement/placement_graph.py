"""Generate Graphviz input for this comparison from the original and revised v14 bases."""
from collections import defaultdict
import json,sys
from pathlib import Path

if not __debug__:raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parent
before=json.loads((here.parent/'matching-ternary-rate/schedule-totals.json').read_bytes())['threshold']
after=json.loads((here/'weights.json').read_bytes())['numerator']
assert after>before
rates=[f'{v//10**30}.{v%10**30:030d}'.rstrip('0') for v in (before,after)]

def read(path):
    p=json.loads(Path(path).read_bytes())
    rows={('Policy',i):r[0][2:] for i,r in enumerate(p['policies']) if len(r)==1}
    rows.update({('Pair',i):r['query'][2:] for i,r in enumerate(p['couplings'])})
    return p,rows

old,a=read(sys.argv[1])
new,b=read(sys.argv[2])
assert a.keys()==b.keys()
assert old['private']==new['private'] and old['closed']==new['closed']
groups=defaultdict(list)
for key in a:
    if a[key]!=b[key]:
        groups[tuple(a[key]),tuple(b[key])].append(key)
updates=set()
for (u,w),(v,z) in zip(old['custom'],new['custom'],strict=True):
    assert w==z
    if u!=v:updates.add((tuple(u),tuple(v)))
assert updates==groups.keys() and len(groups)==7 and sum(map(len,groups.values()))==9

# Keep both panels in the same order and avoid crossing the tree edges.
order=[('Policy',40),('Policy',42),('Pair',13),('Pair',7),('Pair',32),('Pair',33),('Pair',40)]
rows=sorted(groups.items(),key=lambda item:order.index(item[1][0]))
print('digraph schedule {\ngraph [bgcolor="#fcfcf9",pad="0.22",splines=line,outputorder=edgesfirst]')
print('node [shape=box,style="rounded,filled",penwidth=1.1,fontname="DejaVu Sans",fontsize=13,fontcolor="#182e41",margin=0]')
print('edge [arrowsize=0.68,penwidth=1.6]')
def node(name,x,y,label,props):
    print(f'{name} [pos="{x},{y}!",label={label},{props}]')
def title(name,x,y,label,size,color='#182e41'):
    node(name,x,y,f'"{label}"',f'shape=plaintext,style="",fontsize={size},fontname="DejaVu Sans Bold",fontcolor="{color}"')

title('head',0,525,'C₇   /   Provisional thresholds and private tree assignments',20)
title('group',0,446,'REQUEST',11)
title('foot',0,-29,'Colored cells mark the new and previous tree IDs. Each row keeps the same product words.',12,'#486074')
for i,(_,keys) in enumerate(rows):
    label=keys[0][0]+('s' if len(keys)>1 else '')+'  '+', '.join(str(j) for kind,j in keys)
    y=392-i*61
    node(f'q{i}',0,y,f'"{label}"','width=1.74,height=0.48,fillcolor="#e6ecf4",color="#b4c7db",fontname="DejaVu Sans Bold"')
for side,s,accent,tint,txt,centers in [
    (0,-1,'#984516','#fee6cd','BEFORE',{20:414,22:359,19:304,24:249,21:194,25:72}),
    (1,1,'#04685b','#c9f0e4','AFTER',{24:409,27:338,29:267,23:117})]:
    title(f's{side}',s*211,480,txt,13,accent)
    title(f'r{side}',s*211,451,rates[side],15,accent)
    title(f'f{side}',s*400,470,'TREE IDs',11,accent)
    for k,y in centers.items():
        width=sum(c in 'ab' for c in old['private'][k-19])
        node(f't{side}_{k}',s*400,y,f'<<B>Tree {k}</B><BR/><FONT POINT-SIZE="11">{width} leaves</FONT>>',
             f'width=1.37,height=0.59,color="{accent}",fontcolor="{accent}",fillcolor="{tint}"')
    edges=set()
    for i,((u,v),_) in enumerate(rows):
        cols=''
        name=f'l{side}_{i}'
        for x,z in zip(u,v,strict=True):
            k=(x,z)[side]
            if x!=z:
                assert 19<=k<=48
                edges.add(k)
                port='e' if side else 'w'
                print(f'{name}:{port} -> t{side}_{k} [color="{accent}"]')
                cols+=f'<TD WIDTH="36" HEIGHT="34" BGCOLOR="{tint}"><FONT COLOR="{accent}"><B>{k}</B></FONT></TD>'
            else:cols+=f'<TD WIDTH="36" HEIGHT="34">{k}</TD>'
        box=f'<<TABLE BORDER="0" CELLBORDER="1" COLOR="#cad4dc" CELLSPACING="0" CELLPADDING="0" BGCOLOR="#ffffff"><TR>{cols}</TR></TABLE>>'
        node(name,s*211,392-i*61,box,'shape=plain,style=""')
        print(f'q{i} -> {name} [color="#8397a9"]')
    assert edges==centers.keys()
print('}')
