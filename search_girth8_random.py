import sys, random
from wve import *
from search_girth7 import dist_ge
def rand8(n,rng,p3):
    # target degree sequence: mostly 2, some 3/4; add edges keeping girth>=8
    tgt=[2+(rng.random()<p3)+(rng.random()<p3/3) for _ in range(n)]
    adjl=[[] for _ in range(n)]; E=[]
    for _ in range(30*n):
        low=[v for v in range(n) if len(adjl[v])<tgt[v]]
        if not low: break
        u=rng.choice(low)
        c=[v for v in low if v!=u and dist_ge(adjl,u,v,7)]
        if not c:
            c=[v for v in range(n) if v!=u and len(adjl[v])<4 and dist_ge(adjl,u,v,7)]
            if not c:
                if not E: return None
                a,b=E.pop(rng.randrange(len(E))); adjl[a].remove(b); adjl[b].remove(a); continue
        v=rng.choice(c); adjl[u].append(v); adjl[v].append(u); E.append((u,v))
    if min(len(a) for a in adjl)<2: return None
    # connected
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for y in adjl[x]:
            if y not in seen: seen.add(y); st.append(y)
    if len(seen)<n: return None
    return E
seed=int(sys.argv[1]); rng=random.Random(seed); tested=0; hard=0
import time; t0=time.time(); T=float(sys.argv[2])
while time.time()-t0<T:
    n=rng.randint(10,60); E=rand8(n,rng,rng.choice([0.05,0.15,0.3,0.6,1.0]))
    if not E: continue
    adj=adj_from_edges(n,E)
    if girth(n,adj)!=8: continue
    tested+=1
    em=edge_masks(n,adj); s=random_sizes(n,adj,em,300,rng)
    if len(s)>1: continue
    hard+=1
    r=cpsat_range(n,adj)
    if r is None or r[0][0]==r[1][0]: print("SURVIVOR",n,E,r and (r[0][0],r[1][0]),flush=True)
print("seed",seed,"tested",tested,"needed_exact",hard)
