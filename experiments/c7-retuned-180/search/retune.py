from joint import *
from pathlib import Path
import floatroot
doc=json.load(open(sys.argv[1]))
d.update(doc)
dest=sys.argv[2]
T=[freeze(t) for k,t in [(doc['start'],doc['trees'])]+doc['later'] for _ in range(k)]
F=freeze(doc['inner'][1])
def evaluate(T,F):
    Q=[{i:parity(i) for i in range(1,12)}]
    for t in T:Q.append(stage(Q[-1],t))
    return end(Q[-1],F),Q
def saveit():
    out=dict(doc,inner=[words,F],trees=T[0],start=1,later=[])
    for t in T[1:]:
        if out['later'] and out['later'][-1][1]==t:out['later'][-1][0]+=1
        else:out['later'].append([1,t])
    p=Path(dest+'.tmp')
    p.write_text(json.dumps(out,separators=(',',':')))
    p.replace(dest)
def select(q,T,g,choices):
    ev=evaluator(q)
    result=[]
    for idx,(ts,rows) in enumerate(zip(T,d['rows'])):
        a,b=g[idx+1]
        ts=list(ts)
        for j,orig in enumerate(ts):
            co=defaultdict(float)
            keys=list(map(ev,ts))
            for u,w in rows:
                co[w[j]]+=(a*pol[u][0]+b*pol[u][1])*prod(v[x] for k,(v,x) in enumerate(zip(keys,w))if k!=j)
            def score(t):
                vec=ev(t)
                return sum(c*vec[x] for x,c in co.items())
            t=max(choices[idx,j],key=score)
            if score(t)>score(orig)+1e-17:ts[j]=t
        result.append(tuple(ts))
    return tuple(result)
choices=defaultdict(set)
for epoch in range(int(sys.argv[3])):
    rate=floatroot.root(dict(doc,trees=T[0],start=1,later=[(1,t)for t in T[1:]],inner=(words,F)))
    floatroot.value(doc,rate)
    pol.update(opt.pol)
    score,Q=evaluate(T,F)
    print('root',epoch,format(rate,'.15f'),score-1,flush=True)
    for t in T:
        for i,ts in enumerate(t):
            for j,u in enumerate(ts):choices[i,j].add(u)
    FF=improve(Q[-1],[F],None,3)[0]
    if end(Q[-1],FF)>score:
        F=FF;score=end(Q[-1],F)
    grad=deriv(Q[-1],F,None)
    TT=T[:]
    for i in range(len(T)-1,0,-1):
        if len(T)-i in (1,2,3,5,9,14,22,36):
            a=improve(Q[i],T[i],grad)
            for k,ts in enumerate(a):
                for j,u in enumerate(ts):choices[k,j].add(u)
        TT[i]=select(Q[i],T[i],grad,choices)
        grad=deriv(Q[i],TT[i],grad)
    gain,R=evaluate(TT,F)
    print('gain',gain-1, 'tables',len(set(TT)),flush=True)
    if gain>score:score,Q,T=gain,R,TT
    saveit()
    if score-1<1e-13:break
