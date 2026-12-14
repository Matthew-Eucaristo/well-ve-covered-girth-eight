#!/usr/bin/env python3
"""Run all quick computational checks. Requires: python3, ortools, nauty (geng, multig).
  1. exact checker: brute force (definition) vs CP-SAT (private-edge criterion) on cycles
  2. exhaustive girth>=8, delta>=2 search by cyclomatic number c and order <= N
  3. hypothesis-free checks of every exchange set used in proof.tex
  4. McGee graph (the (3,7)-cage) is not well-ve-covered
None of this is a proof of the theorem; the proof is proof.tex."""
import random, subprocess, sys
from wve import *
import search_girth8, search_girth7, check_exchanges

def cycles():
    out={}
    for k in range(3,15):
        n,e=cycle(k); adj=adj_from_edges(n,e)
        b=sorted(brute_sizes(n,adj)); r=cpsat_range(n,adj)
        assert (b[0],b[-1])==(r[0][0],r[1][0]), k
        out[k]=b
    assert [k for k in out if len(out[k])==1]==[3,4,5,6,7,9]
    return out

def exhaustive(c,N):
    rng=random.Random(1); tot=0; surv=[]
    for kp in range(1,3*c):
        for k,edges,loops in search_girth8.cores(kp,c,N//7):
            if k>2*(c-1): continue
            for lens,ll in search_girth8.assignments(k,edges,loops,N,8):
                n,E=search_girth8.build(k,edges,loops,lens,ll); adj=adj_from_edges(n,E)
                if girth(n,adj)<8: continue
                tot+=1
                if len(random_sizes(n,adj,edge_masks(n,adj),300,rng))>1: continue
                r=cpsat_range(n,adj)
                if r is None or r[0][0]==r[1][0]: surv.append((n,E))
    return tot,surv

def mcgee():
    n,E=search_girth7.lcf(24,[12,7,-7]); adj=adj_from_edges(n,E)
    r=cpsat_range(n,adj); return girth(n,adj),r[0][0],r[1][0]

if __name__=='__main__':
    print("cycles C_3..C_14 sizes:",cycles())
    for c,N in ((2,30),(3,22)):
        tot,surv=exhaustive(c,N); print(f"girth>=8, delta>=2, cyclomatic number {c}, order<={N}: {tot} graphs, survivors {surv}")
        assert not surv
    print("exchange checks:",check_exchanges.run(0,1500))
    g,lo,hi=mcgee(); print("McGee graph: girth",g,"min/max minimal independent ve-dominating set:",lo,hi); assert (g,lo,hi)==(7,5,8)
    print("ALL CHECKS PASSED")
