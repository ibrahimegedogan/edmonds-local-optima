"""Exact r-edge extension and maximum cost for small connected nonbipartite PM graphs."""
import random
from collections import Counter
from check import *


def test(g):
    n=len(g)//2
    perfect=[frozenset(m) for m in matchings(g,set(g))]
    assert perfect
    reach=0
    all_m=[frozenset()]
    for r in range(1,n):
        covered=set(z for p in perfect for z in map(frozenset,combinations(p,r)))
        all_m={m|{e} for m in all_m for e in map(lambda a:edge(*a),g.edges)
               if not any(v in e for f in m for v in f)}
        if all_m!=covered:
            break
        reach=r
    if reach==0:
        return (0,0)
    worst=0
    for x,y in combinations(g,2):
        for m in matchings(g,set(g)-{x,y}):
            val=len(shortest(g,x,y,m))//2
            if val>worst:
                worst=val
                if val>(n+reach)//(reach+1):
                    print("COUNTER",reach,n,x,y,m,val,sorted(g.edges),flush=True)
                    return reach,-val
    return reach,worst


if __name__=="__main__":
    rng=random.Random(920844)
    for n in range(2,7):
        cnt=Counter()
        gs=([g for g in nx.graph_atlas_g() if len(g)==2*n] if n<=3 else
            [nx.gnp_random_graph(2*n,rng.uniform(.17,.66),seed=rng) for _ in range(330)])
        for g in gs:
            if nx.is_connected(g) and not nx.is_bipartite(g) and pm(g):
                cnt[test(g)]+=1
        print("n",n,"counts by (maximum r, R if r>0)",sorted(cnt.items()),flush=True)

