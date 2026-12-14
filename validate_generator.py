import subprocess,sys
from wve import *
from search_girth8 import *
import networkx as nx
# compare generator (G=5) against geng for all connected delta>=2 girth>=5 graphs
def canon(n,E):
    g=nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(E)
    return nx.weisfeiler_lehman_graph_hash(g,iterations=5)
for n in range(5,13):
    ref={}
    out=subprocess.run(f"nauty-geng -cqtf -d2 {n}",shell=True,capture_output=True,text=True).stdout.split()
    for s in out:
        g=nx.from_graph6_bytes(s.encode()); m=g.number_of_edges(); c=m-n+1
        ref.setdefault(c,set()).add(canon(n,list(g.edges())))
    for c in sorted(ref):
        if c<2 or c>3: continue
        mine=set()
        for kp in range(1,3*c):
            for k,edges,loops in cores(kp,c,n//4):
                if k>2*(c-1): continue
                for lens,ll in assignments(k,edges,loops,n,5):
                    nn,E=build(k,edges,loops,lens,ll)
                    if nn==n and girth(nn,adj_from_edges(nn,E))>=5: mine.add(canon(nn,E))
        print(n,c,len(ref[c]),len(mine),ref[c]==mine)
