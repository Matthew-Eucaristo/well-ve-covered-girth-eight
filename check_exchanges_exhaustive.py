"""Adversarial check: for EVERY connected graph with delta>=2, girth>=8, cyclomatic number c and
order <= N (this includes graphs with bridges, dumbbells, theta graphs, C9-like pieces, ...),
enumerate EVERY efficient dominating set and assert every hypothesis-free claim of proof.tex
on every configuration (check_exchanges.check_graph)."""
import sys
from wve import adj_from_edges, girth
import search_girth8 as g
from check_exchanges import check_graph

def all_eds(n,adj):
    N=[adj[v]|(1<<v) for v in range(n)]; full=(1<<n)-1; out=[]
    def rec(cov,chosen):
        if cov==full: out.append(list(chosen)); return
        v=(~cov&full); v=(v&-v).bit_length()-1      # lowest uncovered vertex
        m=N[v]
        while m:
            b=m&-m; c=b.bit_length()-1; m^=b
            if N[c]&cov==0: chosen.append(c); rec(cov|N[c],chosen); chosen.pop()
    rec(0,[]); return out

def run(c,N):
    stats={}
    def cnt(k): stats[k]=stats.get(k,0)+1
    for kp in range(1,3*c):
        for k,edges,loops in g.cores(kp,c,N//7):
            if k>2*(c-1): continue
            for lens,ll in g.assignments(k,edges,loops,N,8):
                n,E=g.build(k,edges,loops,lens,ll); adj=adj_from_edges(n,E)
                if girth(n,adj)<8: continue
                cnt('graphs')
                for cen in all_eds(n,adj):
                    cnt('efficient_dominating_sets')
                    blocks=[[u for u in range(n) if adj[h]>>u&1] for h in cen]
                    check_graph(n,E,cen,blocks,cnt)
    return stats
if __name__=='__main__':
    c,N=int(sys.argv[1]),int(sys.argv[2]); print("c",c,"N",N,run(c,N))
