import sys, subprocess, random, heapq
from wve import *
def cores(kp, c, maxloops):
    """yield (kreal, edges[(u,v)], loops[v]) for multigraph cores with cyclomatic number c using kp marker-vertices"""
    for L in range(0, min(maxloops,kp-1)+1):
        k=kp-L; m=k+c-1
        if k<1: continue
        if k==1:
            if L==c and kp==L+1 and L>=2: yield (1,[],[0]*L)
            continue
        if m<kp-1: continue
        if 2*(m-L)+2*L < 3*k: continue
        cmd=f"nauty-geng -cq {kp} | nauty-multig -q -T -e{m}"
        out=subprocess.run(cmd,shell=True,capture_output=True,text=True).stdout
        for line in out.splitlines():
            t=list(map(int,line.split())); n,ne=t[0],t[1]
            E=[]; deg=[0]*n
            for i in range(ne):
                u,v,mu=t[2+3*i:5+3*i]
                for _ in range(mu): E.append((u,v))
                deg[u]+=mu; deg[v]+=mu
            leaves=[v for v in range(n) if deg[v]==1]
            if len(leaves)!=L: continue
            ls=set(leaves); ok=True; loops=[]; edges=[]
            ren={}; 
            for v in range(n):
                if v not in ls: ren[v]=len(ren)
            d2=[0]*k
            for u,v in E:
                if u in ls and v in ls: ok=False;break
                if u in ls: loops.append(ren[v]); d2[ren[v]]+=2
                elif v in ls: loops.append(ren[u]); d2[ren[u]]+=2
                else: edges.append((ren[u],ren[v])); d2[ren[u]]+=1; d2[ren[v]]+=1
            if not ok or min(d2)<3: continue
            yield (k,sorted(edges),loops)
def sp(k,wadj,s,t,limit):
    dist={s:0}; h=[(0,s)]
    while h:
        d,u=heapq.heappop(h)
        if u==t: return d
        if d>dist.get(u,1e9) or d>=limit: continue
        for v,w in wadj[u]:
            if d+w<dist.get(v,1e9): dist[v]=d+w; heapq.heappush(h,(d+w,v))
    return 10**9
def assignments(k,edges,loops,N,G=8):
    base=k+(G-1)*len(loops)
    if base>N: return
    m=len(edges); lens=[0]*m; wadj=[[] for _ in range(k)]
    def rec(i,used):
        if i==m:
            # loops: distribute extra
            def lrec(j,used2,ll):
                if j==len(loops): yield (list(lens),list(ll)); return
                lo=G
                if j>0 and loops[j]==loops[j-1]: lo=ll[-1]
                for x in range(lo, G+(N-used2)+1):
                    yield from lrec(j+1,used2+x-G,ll+[x])
            yield from lrec(0,used,[]); return
        u,v=edges[i]
        lo=1
        if i>0 and edges[i-1]==(u,v): lo=lens[i-1]
        d=sp(k,wadj,u,v,G)
        lo=max(lo,G-d)
        for x in range(lo, N-used+2):
            lens[i]=x; wadj[u].append((v,x)); wadj[v].append((u,x))
            yield from rec(i+1,used+x-1)
            wadj[u].pop(); wadj[v].pop()
    yield from rec(0,base)
def build(k,edges,loops,lens,ll):
    E=[]; n=k
    for (u,v),x in zip(edges,lens):
        prev=u
        for _ in range(x-1): E.append((prev,n)); prev=n; n+=1
        E.append((prev,v))
    for v,x in zip(loops,ll):
        prev=v
        for _ in range(x-1): E.append((prev,n)); prev=n; n+=1
        E.append((prev,v))
    return n,E
if __name__=='__main__':
    c=int(sys.argv[1]); N=int(sys.argv[2]); G=int(sys.argv[3]) if len(sys.argv)>3 else 8
    rng=random.Random(1); tot=0; surv=0
    for kp in range(1,2*(c-1)+c+1):
        for k,edges,loops in cores(kp,c,(N)//7):
            if k>2*(c-1): continue
            for lens,ll in assignments(k,edges,loops,N,G):
                n,E=build(k,edges,loops,lens,ll); adj=adj_from_edges(n,E)
                if girth(n,adj)<G: continue
                tot+=1
                em=edge_masks(n,adj)
                s=random_sizes(n,adj,em,300,rng)
                if len(s)>1: continue
                r=cpsat_range(n,adj)
                if r is None or r[0][0]==r[1][0]:
                    surv+=1; print("SURVIVOR",n,girth(n,adj),E,r and (r[0][0],r[1][0]),flush=True)
    print("c",c,"N",N,"graphs",tot,"survivors",surv)
