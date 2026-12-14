"""Hypothesis-free sanity checks of every exchange set used in proof.tex.
Random graphs of girth >= 8 with a planted efficient dominating set D and a planted
9-cycle  d a x e z w f y b d  (d,e,f in D).  We do NOT assume well-ve-coveredness;
we only test the purely graph-theoretic claims (independence, ve-domination,
private edges, shape of blocked centers, domination of the simultaneous exchange)."""
import random, sys, itertools
from wve import adj_from_edges, girth, edge_masks, is_ind, is_ved

def dist_ge(adjl,u,v,lim):
    seen={u}; fr=[u]
    for _ in range(1,lim):
        nf=[]
        for p in fr:
            for q in adjl[p]:
                if q==v: return False
                if q not in seen: seen.add(q); nf.append(q)
        fr=nf
    return True

def planted(rng, mode):
    # centers with block sizes
    nb=rng.randint(3,9); sizes=[rng.choice([2,2,2,3,3,4]) for _ in range(nb)]
    if mode=='lemma': sizes[0]=2; sizes[1]=2; sizes[2]=rng.choice([3,4])
    elif mode=='three': sizes[0]=sizes[1]=sizes[2]=2
    else: sizes[1]=2
    cen=[]; blocks=[]; n=0; E=[]
    for s in sizes:
        c=n; n+=1; cen.append(c); bl=list(range(n,n+s)); n+=s; blocks.append(bl)
        E+=[(c,u) for u in bl]
    adjl=[[] for _ in range(n)]
    for u,v in E: adjl[u].append(v); adjl[v].append(u)
    def add(u,v):
        E.append((u,v)); adjl[u].append(v); adjl[v].append(u)
    d,e,f=cen[0],cen[1],cen[2]
    a,b=blocks[0][:2]; x,z=blocks[1][:2]; w,y=blocks[2][:2]
    add(a,x); add(z,w)
    if mode!='noedge' : add(b,y)
    cset=set(cen)
    for _ in range(rng.randint(0,6*n)):
        u,v=rng.sample(range(n),2)
        if u in cset or v in cset: continue
        if dist_ge(adjl,u,v,7): add(u,v)
    # every block vertex needs an H-neighbour
    for bl in blocks:
        for u in bl:
            if len(adjl[u])<2:
                c=[v for v in range(n) if v not in cset and v!=u and dist_ge(adjl,u,v,7)]
                if not c: return None
                add(u,rng.choice(c))
    return n,E,cen,blocks

def check_graph(n,E,cen,blocks,cnt):
    adj=adj_from_edges(n,E)
    assert girth(n,adj)>=8
    em=edge_masks(n,adj); D=sum(1<<c for c in cen); B=lambda v:1<<v
    center={u:c for c,bl in zip(cen,blocks) for u in bl}
    blk={c:bl for c,bl in zip(cen,blocks)}
    nb=lambda v:[u for u in range(n) if adj[v]>>u&1]
    # D efficient
    assert is_ind(D,adj) and all((adj[v]|B(v))&D and bin((adj[v]|B(v))&D).count('1')==1 for v in range(n))
    def private(S,v):   # v in S has a private edge
        return any(S&m==B(v) for _,_,m in em)
    def blocked_centers(S,T,removed):
        out=[]
        for h in cen:
            if h in removed: continue
            allnb=all(adj[u]&T for u in blk[h])
            assert allnb == (not private(S,h))
            if allnb: out.append(h)
        return out
    # ---- Claim B: every degree-2 center e, H-neighbours a of x and w of z
    for e in cen:
        if len(blk[e])!=2: continue
        for x,z in (blk[e],blk[e][::-1]):
            for a in nb(x):
                if a==e: continue
                for w in nb(z):
                    if w==e: continue
                    d,f=center[a],center[w]
                    assert d!=f and d!=e and f!=e and not adj[a]>>w&1
                    cross=[(p,q) for p in blk[d] for q in blk[f] if adj[p]>>q&1]
                    assert len(cross)<=1
                    S=(D&~(B(d)|B(e)|B(f)))|B(a)|B(w)
                    assert is_ind(S,adj)
                    good=[(p,q) for p,q in cross if p!=a and q!=w]
                    if not good:
                        assert is_ved(S,em); cnt('claimB_sets')
                        continue
                    (b,y),=good
                    # ---- Step 2: exchange at e
                    for (dd,aa,xx,zz,ww,ff,yy,bb) in ((d,a,x,z,w,f,y,b),(f,w,z,x,a,d,b,y)):
                        for wp in blk[ff]:
                            if wp in (ww,yy): continue
                            T=B(xx)|B(zz)|B(bb)|B(wp)
                            S=(D&~(B(dd)|B(e)|B(ff)))|T
                            assert is_ind(S,adj) and is_ved(S,em)
                            assert all(private(S,t) for t in (xx,zz,bb,wp))
                            bl=blocked_centers(S,T,(dd,e,ff))
                            Sb=S
                            for h in bl:
                                Sb&=~B(h)
                                u,v=blk[h]; assert len(blk[h])==2
                                t1=(adj[u]>>xx&1 and adj[v]>>wp&1) or (adj[v]>>xx&1 and adj[u]>>wp&1)
                                t2=(adj[u]>>zz&1 and adj[v]>>bb&1) or (adj[v]>>zz&1 and adj[u]>>bb&1)
                                assert t1 or t2; cnt('step2_blocked')
                            assert is_ved(Sb,em); cnt('step2_sets')
                    # ---- three low centers
                    if len(blk[d])==2 and len(blk[f])==2:
                        for trip in ((a,z,y),(x,w,b)):
                            S=(D&~(B(d)|B(e)|B(f)))|sum(B(t) for t in trip)
                            assert is_ind(S,adj) and all((adj[v]|B(v))&S for v in range(n)); cnt('three_low_sets')
                    # ---- Lemma L: cycle d a x e p q f y b d, deg d = deg e = 2
                    for (dd,aa,xx,p,q,ff,yy,bb) in ((d,a,x,z,w,f,y,b),(f,w,z,x,a,d,b,y)):
                        if len(blk[dd])!=2: continue
                        ht={}
                        for t in blk[ff]:
                            if t in (q,yy): continue
                            T=B(aa)|B(bb)|B(p)|B(t)
                            S=(D&~(B(dd)|B(e)|B(ff)))|T
                            assert is_ind(S,adj) and is_ved(S,em)
                            assert all(private(S,s) for s in (aa,bb,p,t))
                            bl=blocked_centers(S,T,(dd,e,ff)); Sb=S
                            for h in bl:
                                Sb&=~B(h); assert len(blk[h])==2
                                u,v=blk[h]
                                I=[(u_,v_) for u_,v_ in ((u,v),(v,u)) if adj[u_]>>aa&1 and adj[v_]>>t&1]
                                II=[(u_,v_) for u_,v_ in ((u,v),(v,u)) if adj[u_]>>bb&1 and adj[v_]>>p&1]
                                assert I or II
                                if I: ht[t]=(h,)+I[0]; cnt('lemma_typeI')
                                if II: cnt('lemma_typeII')
                            assert is_ved(Sb,em); cnt('lemma_sets')
                        if len(ht)==len(blk[ff])-2 and len(blk[ff])>=3:
                            ht[q]=(e,xx,p)
                            rem=B(dd)|B(ff)|sum(B(h) for h,_,_ in ht.values())
                            S=(D&~rem)|B(aa)|B(yy)|sum(B(v) for _,_,v in ht.values())
                            assert bin(S).count('1')==bin(D).count('1')
                            assert is_ind(S,adj) and all((adj[v]|B(v))&S for v in range(n)); cnt('simultaneous_sets')

def run(seed,iters):
    rng=random.Random(seed); stats={}
    def cnt(k): stats[k]=stats.get(k,0)+1
    for it in range(iters):
        mode=rng.choice(['lemma','three','any','noedge'])
        r=planted(rng,mode)
        if not r: continue
        n,E,cen,blocks=r
        check_graph(n,E,cen,blocks,cnt)
    return stats
if __name__=='__main__':
    print(run(int(sys.argv[1]) if len(sys.argv)>1 else 0, int(sys.argv[2]) if len(sys.argv)>2 else 3000))
