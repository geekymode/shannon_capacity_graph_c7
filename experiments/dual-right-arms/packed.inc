original_sequences=joint_sequences
def joint_sequences(doc,frames,expected,sizes,custom,quartets=False):
    from marked import RADIX as z
    from tiles import split
    def rec(s,active):
        if len(s)==1:
            a,d=(19,26) if s=='a' else (26,19)
            return 1,359*z,8*z,322*z,a*z,d*z,a*z,(322+d)*z,322*z,(322+a)*z,d*z,d*z
        l,r=split(s)
        m,B,H,N,A,D,I,X,T,J,K,U=rec(l,active)
        n,b,h,f,a,d,_,_,_,_,_,_=rec(r,[])
        p,q=pq[m] if m in active else (N,A+D)
        return (m+n,B*b+H*(a+d)+h*(A+D),H*f+N*h,N*f+(A+D)*(a+d),A*f+N*d,D*f+N*a,
                I*f+p*d,X*f+q*d+a,T*f+q*d+(A+D)*a,J*f+d,K*f+a,U*f+a)
    out=original_sequences(doc,frames,expected,sizes,custom,quartets)
    frames=dict(frames)
    # Independently compute the first three moments (all, pure, signed).
    aliases=str.maketrans('ADHVXYJK','DAVHYXKJ')
    products=dict(A='AN ND',D='DN NA',N='NN AA AD DA DD',B='BB HD VA DV AH',
      H='HN NV',V='VN NH',X='XN AD DD *A',Y='YN AA DA *D',J='JN *D',K='KN *A')
    for c in 'FWZ':products[c]=products['N']
    for label,(a,b,i,j) in joins.items():
        def transform(k,flip):
            raw,relations=frames[k]
            convert=lambda s:s.translate(aliases) if flip else s
            return {convert(s):v for s,v in raw.items()},{convert(s) for s in relations}
        l,le=transform(a,i);r,re=transform(b,j)
        l['*']=(1,0,0)
        def gap(t,u):return t[0]+u[0] in le or t[1]+u[1] in re
        parts={c:w.split() for c,w in products.items()}
        assert all(gap(u,v) for words in parts.values() for u,v in combinations(words,2))
        rel={u+v for u in parts for v in parts if all(gap(t,w) for t in parts[u] for w in parts[v])}
        counts={s:tuple(sum(l[t][k]*r[u][k] for t,u in rows) for k in range(3)) for s,rows in parts.items()}
        frames[int(label)]=(counts,rel)
    for key,parts in splits.items():
        k=int(key)
        if k not in frames:continue
        raw,original=frames[k]
        L,R=(sum(n*z**int(d) for d,n in parts[c].items()) for c in 'LR')
        assert L+R==raw['X'][0]
        permit=set(original)|{'LH','HL','LR','RL'}
        for e in original:
            if 'X' in e:permit.update(e.replace('X',c) for c in 'LR')
        frames[k]=(dict(raw,L=(L,0,0),R=(R,0,0)),permit)
    pq={}
    for level,batch in enumerate(recipe):
        results={}
        for key,dims,rows,ed in batch:
            if level==2 and tuple(key) not in out:continue
            ts=dict(frames);sz=dict(sizes);ids=dims.copy()
            for i,s,use in ed:
                m,B,H,N,A,D,I,X,R,J,K,U=rec(s,use)
                vals=dict(B=B,H=H,V=H,A=I,X=X,D=D,N=R,F=R,Z=R,W=R,J=J,K=K,L=X-U,R=U)
                edges=set('BH HB BV VB AH HA AX XA XV VX AD DA DV VD JH HJ KV VK JD DJ KA AK JK KJ LH HL LR RL LA AL LV VL RA AR RV VR'.split())
                for y in 'NFZW':
                    for a in 'ADHV':edges.update((a+y,y+a))
                ids[i]=90+i;ts[ids[i]]=({k:(v,0,0) for k,v in vals.items()},edges)
                sz[ids[i]]=max((v.bit_length()-1)//8704 for v in vals.values())
            patches=arm_records.get((level,str(key)),())
            assert (level<2 and len(patches)<=1) or (level==2 and len(ed)+len(patches)<=4)
            assert len({p[0] for p in patches})==len(patches)
            for patch in patches:
                pos,k,actions=patch
                tree,steps=next((s,w)for i,s,w in ed if i==pos)
                lt,rt=split(tree)
                pr,suf=split(rt)
                m,B,H,N,A,D,I,X,T,J,K,U=rec(lt,steps)
                left=dict(B=B,H=H,V=H,N=N,A=A,D=D,I=I,X=X,T=T,J=J,K=K,L=X-U,R=U)
                left['*']=1
                left['P'],left['Q']=pq[m] if m in steps else (N,A+D)
                plen,_,_,baseN,baseA,baseD,*_=rec(pr,[])
                assert plen==k
                _,_,_,_,ca,cd,*_=rec(suf,[])
                inc=pq[k][0]-baseN
                dec=pq[k][1]-baseA-baseD
                # Transfer mass only for the selected summand and comparison.
                pairs=dict(B='BB HD VA DV AH',H='HN NV',V='VN NH',A='IN PD',D='DN NA',X='XN QD *A',
                           J='JN *D',K='KN *A',L='LN QD',R='RN *A')
                for c in 'NFZW':pairs[c]='TN QD AA DA'
                E=set('BH BV NH NV NA ND AD AH DV IH IX XV IT ID TH TV TD JH KV JD KI JK PQ QN LH LR LI LV RI RV'.split())
                E|={x[::-1]for x in E}
                seen=set(map(tuple,actions))
                org,edge=ts[ids[pos]]
                alt={};blocks={};letters={}
                for t,w in enumerate(rows):
                    if w[pos]=='*':continue
                    ch=chr(1024+t)
                    letters[t]=ch
                    parts=pairs[w[pos]].split()
                    num=org[w[pos]][0]
                    for j,(x,y) in enumerate(parts):
                        for c in 'AD':
                            if (t,j,c)in seen:
                                assert y==c or y=='N'
                                num+=left[x]*(cd if c=='A' else ca)*(dec if y=='N' else inc)
                    assert num>0
                    alt[ch]=(num,0,0)
                    blocks[t]=parts
                def arm_ok(t,v):
                    for a,(x,y) in enumerate(blocks[t]):
                        if y in 'AD' and (t,a,y)in seen:
                            for b,(f,h) in enumerate(blocks[v]):
                                if h=='N' and x+f not in E and (v,b,y)not in seen:return False
                    return True
                adj={letters[t]+letters[v]for t,v in product(letters,repeat=2)if rows[t][pos]+rows[v][pos] in edge and arm_ok(t,v) and arm_ok(v,t)}
                ts[ids[pos]]=(alt,adj)
                rows=[''.join(w[:pos])+letters.get(t,'*')+''.join(w[pos+1:])for t,w in enumerate(rows)]

            cols=[i for i,k in enumerate(dims) if k<=18]
            # Bound the degree per row, since three individual maxima need not coincide.
            degree=max(sum(0 if x=='*' else (ts[k][0][x][0].bit_length()-1)//8704 for k,x in zip(ids,w)) for w in rows)
            assert degree<=600
            sz.update({k:0 for k in ids})
            sz[next(k for k in ids if ids.count(k)==1)]=degree
            shape=tuple(ids)
            data=original_sequences(doc,ts,[shape],sz,[(ids,rows)],True)[shape]
            if level<2:
                j,=cols
                results[key]=[sum(c*z**e for r,p in data.items() if r[j]==bit for e,c in p.items()) for bit in (0,1)]
            else:
                def transfer(r):
                    src=iter(r[j] for j in cols)
                    return tuple(next(src) if k<=18 else 0 for k in key)
                new={transfer(r):p for r,p in data.items()}
                assert new.keys()==out[tuple(key)].keys()
                out[tuple(key)]=new
        pq=results
    return out
