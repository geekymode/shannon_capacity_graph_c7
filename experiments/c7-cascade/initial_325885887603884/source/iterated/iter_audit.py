"""Second verifier. Use disjoint cell boxes, relation composition and decimal lower bounds."""
import sys,json
from decimal import Decimal as D, getcontext, ROUND_FLOOR
from collections import Counter
from itertools import combinations,product
from functools import cache
from pathlib import Path
assert __debug__
getcontext().prec=90
getcontext().rounding=ROUND_FLOOR
one=D(1)

@cache
def cells(w):
    assert w in range(7**5)
    digits=[]
    for i in range(5):
        w,k=divmod(w,7)
        digits.append((k,(k+1)%7))
    return frozenset(product(*digits))
def box(words):
    cover=frozenset().union(*(cells(x)for x in words))
    assert len(cover)==32*len(words)>0
    return cover

def check(doc,stages=None):
    atoms=doc['seed']
    cloud={a:box(v)for a,v in atoms.items()}
    e=cloud['N'];o=cloud['A']|cloud['D']
    assert len(e)==322*32 and len(o)==45*32 and e.isdisjoint(o)
    places={};count={};components={};boxes={}
    @cache
    def touch(i,j):
        if i<0 or j<0:return True
        assert places[i]==places[j]
        if i in boxes:return not boxes[i].isdisjoint(boxes[j])
        return any(touch(l,u)and touch(r,v) for l,r in components[i]for u,v in components[j])
    def width(i):return -i if i<0 else places[i]
    def classes(i):return {(0,0):1}if i<0 else count[i]
    for i,spec in enumerate(doc['public']):
        val=Counter()
        if isinstance(spec[0],int):
            places[i]=1;boxes[i]=box(spec)
            for w in spec:
                t=cells(w)
                assert not t.isdisjoint(e|o)
                val[1,int(t.isdisjoint(o))-int(t.isdisjoint(e))]+=1
        else:
            components[i]=spec
            (a,b),={(width(l),width(r))for l,r in spec}
            places[i]=a+b
            for l,r in spec:
                for (m,k),x in classes(l).items():
                    for (n,h),y in classes(r).items():val[m+n,k*h]+=x*y
            for (l,r),(u,v)in combinations(spec,2):assert not(touch(l,u)and touch(r,v))
        count[i]=val
    # Check actual physical separation recursively, keeping every advertised relation.
    def lift(a,b,children,old):
        def gap(s,t):return (s[0],t[0])in a or (s[1],t[1])in b
        for pieces in children.values():assert all(gap(s,t) for s,t in combinations(pieces,2))
        return {(x,y)for x in old for y in old if all(gap(s,t)for s in children[x]for t in children[y])}
    def freeze(t):return tuple(map(freeze,t))if isinstance(t,list)else t
    @cache
    def shape(t,kind=0):
        if isinstance(t,str):
            assert t in ['a','b']
            M=cloud.copy()
            if t=='b':M.update(H=M['V'],V=M['H'],A=M['D'],D=M['A'])
            M.update(T=M['N'],I=M['A'],G=M['D'],J=M['N']|M['A'],X=M['N']|M['D'],K=M['D'],R=M['D'],L=M['N'])
            M.update(Y=M['I'],Z=M['L'],W=M['X'])
            return 1,{(k,h)for k in M for h in M if M[k].isdisjoint(M[h])}
        assert len(t)in [2,4]
        ordinary=len(t)==4
        assert ordinary or kind==0
        a,A=shape(t[0],(2 if kind==2 else 1) if ordinary else 0)
        b,B=shape(t[1],2 if kind else 0)
        s,r=t[2:]if ordinary else (0,0)
        assert s in (0,1)and r in (0,1)
        if s or r:
            assert kind!=2 and a<=len(doc['rows'])
            A=A|{('P','Q'),('Q','P'),('Q','N'),('N','Q')}
        n,h,k=('N','A','D')if ordinary else ('T','I','G')
        X=['QG']if s else [h+'G',k+'G']
        Y=['QI']if r else [h+'I',k+'I']
        rules={'H':['HT',n+'V'],'V':['VT',n+'H'],'B':['BB','HG','VI',k+'V',h+'H'],
               'I':['IT',('P'if s else n)+'G'],'G':['GT',('P'if r else n)+'I'],
               'T':['TT']+X+Y,'X':['XT','*I']+X,'L':['LT']+X,'R':['RT','*I'],'K':['KT','*I'],'J':['JT','*G']}
        if s and a>doc['yz']:
            rules.update(Y=['YT','PG'],Z=['ZT','QG'])
        else:
            rules.update(Y=['YT',n+'G'],Z=['ZT',h+'G',k+'G'])
        rules['W']=rules['Z']+rules['K']
        if kind:
            rules.update(N=['NN','AA','AD','DA','DD'],A=['AN','ND'],D=['DN','NA'])
        return a+b,lift(A,B,rules,rules)
    for trees in stages or [doc['trees']]:
        for i,(rows,ts)in enumerate(zip(doc['rows'],trees,strict=True),1):
            E=[shape(freeze(t))[1] for t in ts]
            for p,s in rows:assert places[p]==i and len(s)==len(E)
            for (p,s),(q,t)in combinations(rows,2):
                if touch(p,q):assert any(k in edges for k,edges in zip(zip(s,t),E))
    if 'inner'in doc:
        tags,forest=doc['inner']
        edges=[shape(freeze(t))[1]for t in forest]
        for i,x in enumerate(tags):
            assert len(x)==len(forest)and x.strip('*')
            for y in tags[:i]:
                assert any((x[j],y[j])in rel for j,rel in enumerate(edges))
    return count

def evaluate(doc,count,rate,steps,prior=None):
    z=one/(rate**5)
    weights={}
    for p,f in count.items():
        weights[p]=[sum((c*z**m for (m,j),c in f.items()if (j==-1)==q),D(0))for q in [False,True]]
    @cache
    def parity(length):
        a,b=one,D(0)
        for _ in range(length):a,b=z*(322*a+45*b),z*(45*a+322*b)
        return a,b
    pq=prior if prior is not None else {k:parity(k)for k in range(1,len(doc['rows'])+1)}
    def calculate(t):
        if isinstance(t,str):
            i,j=(len(doc['seed'][x])*z for x in ('AD'if t=='a'else'DA'))
            n=322*z
            return 1,(359*z,8*z,n,i,j,n,j,n+i)
        m,(b,h,v,i,g,l,r,j)=calculate(t[0])
        n,(B,H,V,I,G,*_)=calculate(t[1])
        if len(t)==2:u,w=v,i+g;s=y=0
        else:u,w=parity(m);s,y=t[2:]
        p,q=pq[m]if s else (u,w)
        a,c=pq[m]if y else (u,w)
        return m+n,(b*B+h*(I+G)+w*H,h*V+u*H,v*V+q*G+c*I,i*V+p*G,g*V+a*I,l*V+q*G,r*V+I,j*V+G)
    assert list(map(len,[doc['seed'][k]for k in 'BHVN']))==[359,8,8,322]
    def alternate(t):
        if isinstance(t,str):
            _,w=calculate(t)
            return w[3],w[2]
        m,w=calculate(t[0])
        _,r=calculate(t[1])
        y,s=alternate(t[0])
        if len(t)==2:f,g=w[2],w[3]+w[4]
        elif m<=doc['yz']or t[2]==0:f,g=parity(m)
        else:f,g=pq[m]
        return y*r[2]+f*r[4],s*r[2]+g*r[4]
    for stage in range(steps):
        out={}
        for k,rows in enumerate(doc['rows'],1):
            cols=[]
            for t in doc['trees'][k-1]:
                _,(b,h,v,i,g,l,r,j)=calculate(t)
                Y,Z=alternate(t)
                cols.append({'Y':Y,'Z':Z,'W':Z+r,'*':one,'B':b,'H':h,'V':h,'T':v,'I':i,'G':g,'R':r,'K':r,'L':l,'X':l+r,'J':j})
            a=b=D(0)
            for n,s in rows:
                val=one
                for c,u in zip(cols,s,strict=True):val*=c[u]
                a+=val*weights[n][0];b+=val*weights[n][1]
            out[k]=(a,b)
        pq=out
    if steps==0:
        tags,forest=doc['inner']
        value=D(0)
        for word in tags:
            term=one
            for tag,tree in zip(word,forest,strict=True):
                if tag in ('Y','Z'):
                    term*=alternate(tree)[int(tag=='Z')]
                    continue
                _,(b,h,v,i,g,l,r,j)=calculate(tree)
                term*={'*':one,'B':b,'H':h,'V':h,'T':v,'I':i,'G':g,'R':r,'K':r,'L':l,'X':l+r,'J':j}[tag]
            value+=term
        return value
    return pq
if __name__=='__main__':
    doc=json.loads(Path(sys.argv[1]).read_bytes())
    powers=check(doc,[doc['trees']]+[t for r,t in doc.get('later',[])])
    n,d,steps=map(int,sys.argv[2:])
    assert d>0 and 3*d<n<4*d and steps>0 and 10**20%d==0
    x=D(n)/D(d)
    assert (x**5)*D(d**5)==D(n**5)
    done=doc.get('start',steps)
    assert 0<done<=steps
    q=evaluate(doc,powers,x,done)
    for length,tree in doc.get('later',[]):
        assert length>0
        fresh=dict(doc,trees=tree)
        q=evaluate(fresh,powers,x,length,q)
        done+=length
    assert done==steps
    if 'inner'in doc:
        outcome=evaluate(doc,powers,x,0,q)
        print('private terminal sum',outcome)
    else:
        best=max(q,key=lambda k:sum(q[k]))
        assert all(min(n for n,p in powers[i])>=1 for i,_ in doc['rows'][best-1])
        outcome=sum(q[best])
    assert outcome>one
    print('PASS independent cell boxes, actual tree relations, directed decimal arithmetic',x,steps)
