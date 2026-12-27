"""Integer-only C7 verifier for iterated source lists. No matching or fitted schedule."""
from itertools import product,combinations
from functools import cache
from collections import Counter
from pathlib import Path
import sys,json
assert __debug__

def both(edges):
    return {v for u in edges.split() for v in (u,u[::-1])}
plain=both('BH BV NH NV NA ND AD AH DV')
full=both('BH BV TH TV TI TG IG IH GV IX XV JH KV JG KI JK LH LR LI LV RI RV GL JR KL')
full |= both('YH YK YR YZ YW ZH ZV ZK ZR WV')
promote=str.maketrans('NAD','TIG')
def rules(bits,renew=False):
    i,j=bits or (0,0)
    p='PG'if i else 'NG'
    q='QG'if i else 'AG DG'
    r='PI'if j else 'NI'
    s='QI'if j else 'AI DI'
    d=dict(B='BB HG VI DV AH',H='HT NV',V='VT NH',I='IT '+p,G='GT '+r,
           T='TT '+q+' '+s,X='XT '+q+' *I',L='LT '+q,R='RT *I',J='JT *G',K='KT *I')
    d.update(Y='YT '+('PG'if renew else 'NG'),Z='ZT '+('QG'if renew else 'AG DG'))
    d["W"]=d["Z"]+" "+d["K"]
    return {k:(v if bits else v.translate(promote)).split()for k,v in d.items()}
std={k:t.split()for k,t in dict(B='BB HD VA DV AH',H='HN NV',V='VN NH',N='NN AA AD DA DD',A='AN ND',D='DN NA').items()}
def laws():
    for bits,renew in [(None,False),('ordinary',False),*((b,h)for b in product((0,1),repeat=2)for h in (True,False))]:
        if bits=='ordinary':A=B=C=plain;d=std
        else:
            d=rules(bits,renew)
            A=full if not bits else full|plain|both('PQ QN')
            B=C=full
        def safe(x,y):return x[0]+y[0]in A or x[1]+y[1]in B
        for vs in d.values():assert all(safe(x,y)for x,y in combinations(vs,2))
        for a,b in C:assert all(safe(x,y)for x,y in product(d[a],d[b]))
    for a,b in product('NAD',repeat=2):
        roles=[k for k in 'NAD'if a+b in std[k]]
        assert len(roles)==1 and (roles==['N'])==((a=='N')==(b=='N'))
    ren=str.maketrans('NAD','TIG')
    for k in 'BHVNAD':
        actual=[x[0].translate(ren)+x[1] for x in rules((0,0))[k.translate(ren)]]
        assert sorted(actual)==sorted(x.translate(ren)for x in std[k])

@cache
def hood(x):
    assert type(x)==int and 0<=x<16807
    return {sum(y) for y in product(*[[(x//p+d)%7*p for d in (-1,0,1)]for p in (1,7,49,343,2401)])}
def physical(data):
    S=data['seed']
    def independent(words):
        v=set(words)
        assert len(v)==len(words)>0 and all(hood(x)&v=={x}for x in words)
    for reverse in (False,True):
        T={k:set(v)for k,v in S.items()}
        if reverse:T.update(A=T['D'],D=T['A'],H=T['V'],V=T['H'])
        for v in S.values():independent(v)
        T.update(Y=T['A'],Z=T['N'],W=T['N']|T['D'])
        T.update(T=T['N'],I=T['A'],G=T['D'],X=T['N']|T['D'],J=T['N']|T['A'],L=T['N'],R=T['D'],K=T['D'])
        for a,b in plain|full:assert all(hood(x).isdisjoint(T[b])for x in T[a])
    even=set(S['N']);odd=set(S['A']+S['D'])
    assert len(even)==322 and len(odd)==45
    nodes=data['public'];clouds={};sizes={};mass={}
    @cache
    def sep(i,j):
        if min(i,j)<0:return False
        assert sizes[i]==sizes[j]
        if i in clouds:
            assert j in clouds
            return clouds[i].isdisjoint(nodes[j])
        assert j not in clouds
        return all(sep(a,c)or sep(b,d)for a,b in nodes[i]for c,d in nodes[j])
    def spans(j):return -j if j<0 else sizes[j]
    def mask(j):return Counter({(0,True,True):1})if j<0 else mass[j]
    for i,node in enumerate(nodes):
        z=Counter()
        if type(node[0])==int:
            independent(node);sizes[i]=1
            clouds[i]=set().union(*(hood(x)for x in node))
            for v in node:z[1,bool(hood(v)&even),bool(hood(v)&odd)]+=1
        else:
            assert all(type(a)==int and a<i for t in node for a in t)
            (l,r),={(spans(a),spans(b))for a,b in node}
            sizes[i]=l+r
            for (a,b),(c,d)in combinations(node,2):assert sep(a,c)or sep(b,d)
            for a,b in node:
                for (x,e,o),s in mask(a).items():
                    for (y,f,p),u in mask(b).items():
                        z[x+y,(e and f)or(o and p),(e and p)or(o and f)]+=s*u
        assert all(e or o for d,e,o in z)
        mass[i]=z
    for k,(rows,trees)in enumerate(zip(data['rows'],data['trees'],strict=True),1):
        for u,r in rows:assert spans(u)==k and len(r)==len(trees)and set(r)<=set('*BHVTIGXLJRKYZW')
        for (a,x),(b,y)in combinations(rows,2):
            assert sep(a,b)or any(p+q in full for p,q in zip(x,y,strict=True))
    return mass

U=10**60
def solve(data,mass,num,den,depth,trace=False):
    def mul(a,b):return a*b//U
    def prod(v):
        p=U
        for x in v:p=mul(p,x)
        return p
    z=U*den**5//num**5
    pol={i:[sum(c*prod([z]*d)for (d,e,o),c in m.items()if int(not e)==bit)for bit in (0,1)]for i,m in mass.items()}
    p0={k:tuple(((367**k+sign*277**k)//2)*prod([z]*k)for sign in (1,-1))for k in range(1,len(data['rows'])+1)}
    def compile_tree(t,side):
        if type(t)==str:
            assert t in ('a','b')
            v={k:len(x)*z for k,x in data['seed'].items()}
            if t=='b':v.update(A=v['D'],D=v['A'],H=v['V'],V=v['H'])
            v.update(I=v['A'],G=v['D'],T=v['N'],X=v['N']+v['D'],L=v['N'],R=v['D'],K=v['D'],J=v['N']+v['A'])
            v.update(Y=v['I'],Z=v['T'],W=v['X'])
            return 1,lambda pq:v
        assert len(t)in (2,4)
        bits=tuple(t[2:])
        if bits:
            assert all(type(x)==int and x in (0,1)for x in bits)
            assert side!='plain'or not any(bits)
        else:assert side=='main'
        k,left=compile_tree(t[0],('plain'if side=='plain'else 'spine')if bits else 'main')
        h,right=compile_tree(t[1],'main' if side=='main'else 'plain')
        if any(bits):assert k in p0
        options=rules(bits,bool(bits and bits[0] and k>data['yz']))
        def total(pq):
            u,v=dict(left(pq)),right(pq)
            u['*']=U
            if any(bits):u['P'],u['Q']=pq[k]
            w={b:sum(mul(u[x],v[y])for x,y in a)for b,a in options.items()}
            if side!='main':
                for c in 'NAD':w[c]=sum(mul(u[x],v[y])for x,y in std[c])
            return w
        return k+h,total
    def apply(pq):
        done={}
        for k,(rows,ts)in enumerate(zip(data['rows'],tables,strict=True),1):
            keys=[dict(t(pq),**{'*':U})for t in ts]
            a=b=0
            for u,seq in rows:
                w=prod(c[x]for c,x in zip(keys,seq,strict=True))
                a+=mul(w,pol[u][0]);b+=mul(w,pol[u][1])
            done[k]=(a,b)
        return done
    q=p0
    d=0
    for times,trees in [(data.get('start',depth),data['trees']),*data.get('later',[])]:
        assert list(map(len,trees))==list(map(len,data['trees']))and type(times)==int and times>0
        tables=[[compile_tree(t,'main')[1]for t in ts]for ts in trees]
        for _ in range(times):
            d+=1
            q=apply(q)
            if trace and d in (1,2,5,10,20,40,depth):print(d,[round((sum(q[i])-U)/U,11)for i in range(1,4)])
    assert d==depth
    if 'inner'in data:
        words,forest=data['inner']
        keys=[dict(compile_tree(t,'main')[1](q),**{'*':U})for t in forest]
        for s in words:assert len(s)==len(keys)and set(s)<=set('*BHVTIGXLJRKYZW')and set(s)-{'*'}
        for x,y in combinations(words,2):assert any(a+b in full for a,b in zip(x,y))
        return {0:(sum(prod(c[k] for c,k in zip(keys,s))for s in words),0)}
    return q

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_bytes())
    laws();mass=physical(data)
    print('PASS physical projections, role laws and row pairs',len(mass),flush=True)
    n,den,depth=map(int,sys.argv[2:])
    assert 3*den<n<4*den and depth>0
    q=solve(data,mass,n,den,depth,True)
    m=max(q,key=lambda k:sum(q[k]))
    if m:assert all(min(d for d,e,o in mass[i])>0 for i,_ in data['rows'][m-1])
    print('best',m,'excess',sum(q[m])-U,'units of 1e-60')
    assert sum(q[m])>U
    print('PASS',n,den,depth)
