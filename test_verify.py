import random
from wve import *
import verify, check_exchanges, search_girth8

def test_cycles_match_paper():
    # Observation in arXiv:2612.08962: C_n is well-ve-covered iff n in {3,4,5,6,7,9}
    verify.cycles()

def test_bruteforce_equals_cpsat_on_random_graphs():
    rng=random.Random(5)
    for _ in range(60):
        n=rng.randint(4,12); E=[(u,v) for u in range(n) for v in range(u+1,n) if rng.random()<0.3]
        if not E: continue
        adj=adj_from_edges(n,E); b=sorted(brute_sizes(n,adj)); r=cpsat_range(n,adj)
        assert (b[0],b[-1])==(r[0][0],r[1][0])
        # witnesses returned by CP-SAT are genuine minimal independent ve-dominating sets
        em=edge_masks(n,adj)
        for size,wit in r:
            S=sum(1<<v for v in wit)
            assert len(wit)==size and is_ind(S,adj) and is_ved(S,em) and is_minimal(S,em)

def test_private_edge_criterion_equals_definition():
    rng=random.Random(7)
    for _ in range(30):
        n=rng.randint(4,9); E=[(u,v) for u in range(n) for v in range(u+1,n) if rng.random()<0.35]
        adj=adj_from_edges(n,E); em=edge_masks(n,adj)
        for S in range(1<<n):
            if is_ved(S,em):
                by_def=not any(is_ved(S&~(1<<v),em) and (S>>v&1) for v in range(n))
                assert by_def==is_minimal(S,em)

def test_girth():
    for k in range(3,12):
        n,e=cycle(k); assert girth(n,adj_from_edges(n,e))==k
    assert verify.mcgee()==(7,5,8)

def test_small_exhaustive_girth8():
    tot,surv=verify.exhaustive(2,24); assert tot>0 and not surv

def test_exchange_sets():
    s=check_exchanges.run(3,400)
    assert all(s.get(k,0)>0 for k in ('claimB_sets','step2_sets','lemma_sets','three_low_sets','simultaneous_sets'))
