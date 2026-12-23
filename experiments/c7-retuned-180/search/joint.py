from forest import *
import opt,copy
def stage(q,T):
 e=evaluator(q);out={}
 for k,(ts,rows) in enumerate(zip(T,d['rows']),1):
    keys=list(map(e,ts));a=b=0.
    for u,w in rows:
        f=prod(v[x]for v,x in zip(keys,w))
        a+=pol[u][0]*f;b+=pol[u][1]*f
    out[k]=a,b
 return out
def end(q,F):
 vs=list(map(evaluator(q),F))
 return sum(prod(k[a] for k,a in zip(vs,w))for w in words)
def deriv(q,T,grad):
 def val(z):
    if grad is None:return end(z,T)
    out=stage(z,T)
    return sum(a*u+b*v for i,(a,b)in out.items() for u,v in (grad[i],))
 h=1e-6;res={}
 for i,(a,b)in q.items():
    def diff(x,y):
        p=q.copy();p[i]=(a+x,b+y)
        return val(p)
    res[i]=((diff(h,0)-diff(-h,0))/(2*h),(diff(0,h)-diff(0,-h))/(2*h))
 return res
def improve(q,T,g,cycles=1):
 ev=evaluator(q)
 T=list(map(list,T))
 for r in range(cycles):
    for idx,ts in enumerate(T):
        if g is None:rows=[(-1,w)for w in words]
        else:
            a,b=g[idx+1]
            rows=d['rows'][idx]
        for j,t in enumerate(ts):
            keys=list(map(ev,ts));co=defaultdict(float)
            for u,w in rows:
                p=1 if g is None else a*pol[u][0]+b*pol[u][1]
                co[w[j]]+=p*prod(v[x] for k,(v,x)in enumerate(zip(keys,w)) if k!=j)
            def val(v):
                y=ev(v);return sum(x*y[k]for k,x in co.items())
            opts={v for v in edits(t)if size(v)<=45 and valid(v,0)}
            n=max(opts|{t},key=val)
            if val(n)>val(t)+1e-16:ts[j]=n
 return freeze(T)
def save(name,T,F):
 out=d.copy();out['later']=[];out['start']=1
 for t in T[1:]:
    if out['later'] and t==out['later'][-1][1]:out['later'][-1][0]+=1
    else:out['later'].append([1,t])
 out['inner']=[words,F]
 json.dump(out,open(name,'w'))
def optimize(name,outfile,n):
 doc=json.load(open(name));F=freeze(doc['inner'][1])
 T=[freeze(t) for k,t in [(doc['start'],doc['trees'])]+doc['later'] for _ in range(k)]
 def hist():
    Q=[{i:parity(i)for i in range(1,12)}]
    for t in T:Q.append(stage(Q[-1],t))
    return Q
 Q=hist()
 print('base',end(Q[-1],F)-1,flush=True)
 for epoch in range(n):
    old=end(Q[-1],F)
    F=improve(Q[-1],[F],None,2)[0]
    g=deriv(Q[-1],F,None);gs=[]
    for i in reversed(range(len(T))):
        gs.append(g)
        g=deriv(Q[i],T[i],g)
    gs.reverse()
    for k in [1,2,3,4,6,10,16]:
        i=len(T)-k
        new=improve(Q[i],T[i],gs[i])
        if T[i]==new:continue
        start={6:7,10:12,16:32}.get(k,k)
        last={6:5,10:8,16:13}.get(k,k)
        prev=T[:];v=end(Q[-1],F)
        for j in range(last,start+1):T[-j]=new
        R=hist()
        if end(R[-1],F)>v:Q=R
        else:T=prev
        print(epoch,k,end(Q[-1],F)-1,flush=True)
        save(outfile,T,F)
    save(outfile,T,F)
    if end(Q[-1],F)<old+1e-14:break
if __name__=='__main__':optimize(sys.argv[1],sys.argv[2],int(sys.argv[3]))
