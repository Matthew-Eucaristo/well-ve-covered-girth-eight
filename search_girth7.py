import sys, random
from wve import *
def lcf(n,js):
    E=set()
    for i in range(n):
        E.add(tuple(sorted((i,(i+1)%n)))); E.add(tuple(sorted((i,(i+js[i%len(js)])%n))))
    return n,sorted(E)
def dist_ge(adjl,u,v,lim):
    # True if dist(u,v)>=lim
    seen={u}; fr=[u]
    for d in range(1,lim):
        nf=[]
        for x in fr:
            for y in adjl[x]:
                if y==v: return False
                if y not in seen: seen.add(y); nf.append(y)
        fr=nf
    return True
def rand_graph(n,g,dmax,rng):
    adjl=[[] for _ in range(n)]; E=[]
    for _ in range(40*n):
        low=[v for v in range(n) if len(adjl[v])<3]
        if not low: break
        u=rng.choice(low)
        c=[v for v in range(n) if v!=u and len(adjl[v])<dmax and dist_ge(adjl,u,v,g-1)]
        if not c:
            # remove a random edge to escape
            if not E: return None
            a,b=E.pop(rng.randrange(len(E))); adjl[a].remove(b); adjl[b].remove(a); continue
        md=min(len(adjl[v]) for v in c); v=rng.choice([v for v in c if len(adjl[v])==md])
        adjl[u].append(v); adjl[v].append(u); E.append((u,v))
    if min(len(a) for a in adjl)<3: return None
    return n,E
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); cnt=0; seen=set()
    n,E=lcf(24,[12,7,-7]); adj=adj_from_edges(n,E)
    print("McGee girth",girth(n,adj),[ (r[0]) for r in cpsat_range(n,adj)],flush=True)
    for n in range(24,int(sys.argv[2])+1):
        for dmax in (3,4):
            ok=0
            for t in range(int(sys.argv[3])):
                r=rand_graph(n,7,dmax,rng)
                if not r: continue
                _,E=r; adj=adj_from_edges(n,E)
                if girth(n,adj)!=7: continue
                # connected?
                ok+=1
                em=edge_masks(n,adj); s=random_sizes(n,adj,em,300,rng)
                if len(s)>1: continue
                rr=cpsat_range(n,adj)
                if rr is None or rr[0][0]==rr[1][0]: print("SURVIVOR",n,E,rr and (rr[0][0],rr[1][0]),flush=True)
            print(n,dmax,"tested",ok,flush=True)
