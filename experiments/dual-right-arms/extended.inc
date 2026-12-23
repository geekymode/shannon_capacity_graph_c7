def rebuild(text,steps,raw=False):
    stack=[]
    for ch in text:
        if ch=='(':continue
        if ch in 'ab':
            A,D=(19,26) if ch=='a' else (26,19)
            stack.append((1,{c:{1:y} for c,y in zip('BHNVADIXTJKLR',[359,8,322,8,A,D,A,322+D,322,322+A,D,322,D])}))
        else:
            n,r=stack.pop()
            m,l=stack.pop()
            l['*']={0:1}
            l['P'],l['Q']=lift[m] if m in steps else (l['N'],plus((l['A'],l['D'])))
            rules={'A':'AN ND','D':'DN NA','B':'BB HD VA DV AH','N':'NN AA DD AD DA',
                   'H':'HN NV','V':'VN NH','I':'IN PD','X':'XN QD *A','T':'TN QD AA DA','L':'LN QD','R':'RN *A','J':'JN *D','K':'KN *A'}
            stack.append((n+m,{k:plus(poly(l[i],r[j]) for i,j in v.split()) for k,v in rules.items()}))
    (_,d),=stack
    if raw:return d
    d['A']=d['I']
    for c in 'NFZW':d[c]=d['T']
    d['*']={0:1}
    return d
def rebuild_all():
    global lift
    extra={}
    for code,(a,b,i,j) in joins.items():
        def renamed_layer(k,t):
            tr=str.maketrans('ADHVXYJK','DAVHYXKJ')
            return {z.translate(tr) if t else z:v for z,v in T[k].items()}
        U=renamed_layer(a,i);V=renamed_layer(b,j)
        U['*']=star
        def add(*words):return plus(fold(U[u],V[v]) for u,v in words)
        C=dict(B=add('BB','HD','VA','DV','AH'),A=add('AN','ND'),D=add('DN','NA'),
               H=add('HN','NV'),V=add('VN','NH'),J=add('JN','*D'),K=add('KN','*A'),
               X=add('XN','AD','DD','*A'),Y=add('YN','AA','DA','*D'))
        for t in 'NFZW':C[t]=add('NN','AA','AD','DA','DD')
        extra[int(code)]={t:roles(v) for t,v in C.items()}
    def column(k,c):
        if c in 'LR':
            full=select(k,'X')
            L={int(i):n for i,n in splits[str(k)]['L'].items()}
            R={d:n-L.get(d,0) for d,n in full[0].items() if n>L.get(d,0)}
            assert plus((L,R))==full[0] and not full[1]
            return (L if c=='L' else R,{})
        return select(k,c)
    lift={}
    for level,batch in enumerate(recipe):
        fresh={};copies=0
        for avoid,shape0,labels,column_edits in batch:
            tables={i:rebuild(s,u) for i,s,u in column_edits}
            R=defaultdict(Counter)
            edits_here=arm_records.get((level,str(avoid)),())
            assert (level<2 and len(edits_here)<=1) or (level==2 and len(column_edits)+len(edits_here)<=4)
            assert len({e[0] for e in edits_here})==len(edits_here)
            arm_specs={}
            recipe_arm=dict(B='BB HD VA DV AH',H='HN NV',V='VN NH',A='IN PD',D='DN NA',X='XN QD *A',
                       J='JN *D',K='KN *A',L='LN QD',R='RN *A')
            for c in 'NFZW':recipe_arm[c]='TN QD AA DA'
            for edit in edits_here:
                from tiles import split as split_arm
                pos,expected,patch=edit
                expr,active=next((s,u)for i,s,u in column_edits if i==pos)
                original=tables[pos]
                fst,snd=split_arm(expr)
                pre,tail=split_arm(snd)
                length=lambda s:s.count('a')+s.count('b')
                assert length(pre)==expected
                prefix=rebuild(pre,[],True)
                suffix=rebuild(tail,[],True)
                lhs=rebuild(fst,active,True)
                rhs=rebuild(snd,[],True)
                lhs['P'],lhs['Q']=lift[length(fst)]if length(fst)in active else (lhs['N'],plus((lhs['A'],lhs['D'])))
                P,Q=lift[expected]
                lhs['*']={0:1}
                # Each mask says which of the two odd branches consume a new pair.
                alt={}
                for i in range(4):
                    pieces=[poly(prefix['N'],suffix['N'])]
                    for flag,letter,other in [(1,'A','D'),(2,'D','A')]:
                        use=bool(i&flag)
                        pieces.append(poly(Q if use else plus((prefix['A'],prefix['D'])),suffix[other]))
                        alt[letter,i]=plus((poly(prefix[letter],suffix['N']),poly(P if use else prefix['N'],suffix[other])))
                    alt['N',i]=plus(pieces)
                assert all(rhs[c]==alt[c,0]for c in 'NAD')
                changes=defaultdict(int)
                for rownum,place,side in patch:
                    changes[rownum,place]|=1 if side=='A'else 2
                arm_specs[pos]=(original,lhs,rhs,alt,changes)
            for rownum,word in enumerate(labels):
                for pos,(original,lhs,rhs,alt,changes) in arm_specs.items():
                    tables[pos]=original.copy()
                    letter=word[pos]
                    if letter!='*':
                        steps=recipe_arm[letter].split()
                        assert original[letter]==plus(poly(lhs[a],rhs[b])for a,b in steps)
                        tables[pos][letter]=plus(poly(lhs[a],alt.get((b,changes[rownum,j]),rhs[b]))for j,(a,b)in enumerate(steps))

                factors=[(extra[k][c] if k in extra else column(k,c)) if t not in tables else (tables[t][c],{}) for t,(k,c) in enumerate(zip(shape0,word))]
                for e in it.product(range(2),repeat=len(shape0)):
                    term=poly(*(y[z] for y,z in zip(factors,e)))
                    if term:R[tuple(z for k,z in zip(shape0,e) if k<=18)].update(term)
            if level<2:
                fresh[avoid]=[R[0,],R[1,]]
            else:
                for w in lists:
                    if tuple(k if 19<=k<=100 else width(k) for k in w)!=tuple(avoid):continue
                    result={}
                    for e in joint[w]:
                        result[e]=R[tuple(z for k,z in zip(avoid,e) if k<=18)]
                    assert len(result)==len(R) and all(result.values())
                    joint[w]=result;copies+=1
        lift=fresh
        print('fresh pairs',len(fresh),'changed profiles',copies,flush=True)
rebuild_all()
