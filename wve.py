import itertools, random
def adj_from_edges(n, edges):
    adj=[0]*n
    for u,v in edges: adj[u]|=1<<v; adj[v]|=1<<u
    return adj
def girth(n, adj):
    best=10**9
    for s in range(n):
        dist={s:0}; par={s:-1}; q=[s]
        for u in q:
            if 2*dist[u]>=best: break
            m=adj[u]
            while m:
                b=m&-m; v=b.bit_length()-1; m^=b
                if v not in dist: dist[v]=dist[u]+1; par[v]=u; q.append(v)
                elif par[u]!=v: best=min(best,dist[u]+dist[v]+1)
    return best
def closed(n,adj): return [adj[v]|(1<<v) for v in range(n)]
def edge_masks(n,adj):
    N=closed(n,adj); return [(u,v,N[u]|N[v]) for u in range(n) for v in range(u+1,n) if adj[u]>>v&1]
def is_ind(S,adj):
    m=S
    while m:
        b=m&-m; v=b.bit_length()-1; m^=b
        if adj[v]&S: return False
    return True
def is_ved(S,em): return all(S&m for _,_,m in em)
def is_minimal(S,em):
    # every vertex has a private edge
    priv=0
    for _,_,m in em:
        x=S&m
        if x and x&(x-1)==0: priv|=x
    return priv==S
def brute_sizes(n,adj):
    """sizes of all minimal independent ve-dominating sets, by exhaustive subset enumeration (definition only)"""
    em=edge_masks(n,adj); sizes={}
    for S in range(1<<n):
        if is_ind(S,adj) and is_ved(S,em):
            # minimal by definition: no proper subset ve-dominating <=> no single removal ve-dominating
            m=S; ok=True
            while m:
                b=m&-m; m^=b
                if is_ved(S^b,em): ok=False;break
            if ok: sizes.setdefault(bin(S).count('1'),S)
    return sizes
def random_sizes(n,adj,em,tries,rng):
    sizes={}
    vs=list(range(n))
    for _ in range(tries):
        rng.shuffle(vs); S=0
        for v in vs:
            if not adj[v]&S: S|=1<<v
        rng.shuffle(vs)
        for v in vs:
            if S>>v&1 and is_ved(S^(1<<v),em): S^=1<<v
        sizes.setdefault(bin(S).count('1'),S)
        if len(sizes)>1: break
    return sizes
def cpsat_range(n,adj,timeout=60):
    from ortools.sat.python import cp_model
    em=edge_masks(n,adj); res=[]
    for sense in (1,-1):
        m=cp_model.CpModel(); x=[m.NewBoolVar(f'x{i}') for i in range(n)]
        for u,v,_ in em: m.AddBoolOr([x[u].Not(),x[v].Not()])
        priv=[[] for _ in range(n)]
        for u,v,mask in em:
            vs=[i for i in range(n) if mask>>i&1]
            m.AddBoolOr([x[i] for i in vs])
            for w in vs:
                p=m.NewBoolVar(''); priv[w].append(p)
                m.AddImplication(p,x[w])
                for i in vs:
                    if i!=w: m.AddImplication(p,x[i].Not())
        for w in range(n): m.AddBoolOr(priv[w]+[x[w].Not()])
        if sense==1: m.Minimize(sum(x))
        else: m.Maximize(sum(x))
        s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=1
        st=s.Solve(m)
        if st!=cp_model.OPTIMAL: return None
        res.append((int(s.ObjectiveValue()),[i for i in range(n) if s.Value(x[i])]))
    return res
def cycle(n): return n,[(i,(i+1)%n) for i in range(n)]
if __name__=='__main__':
    for k in range(3,15):
        n,e=cycle(k); adj=adj_from_edges(n,e)
        r=cpsat_range(n,adj); print(k,girth(n,adj),sorted(brute_sizes(n,adj)),r[0][0],r[1][0])
