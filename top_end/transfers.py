"""Additional adversarial checks for the input co-budget maps and search examples."""
from ast import literal_eval
from pathlib import Path
from collections import Counter
from itertools import combinations
import networkx as nx
from algorithms import matching,overlap
from verify import direct,labelled
from sat import reduction,match_sat,is_sat,Cadical195,Glucose4

def check(engine):
    C=Counter()
    for g in list(labelled(4))+[nx.path_graph(8),nx.complete_bipartite_graph(4,4),nx.cycle_graph(8)]:
        D=direct(g)
        n=max(len(M) for M,t in D)
        if n<2:
            continue
        padded=nx.disjoint_union(g,nx.complete_graph(4))
        for r in {1,n-1}:
            c=n-r
            for b in {n-1,n-2}:
                yes=any(len(M)<=b and t>r for M,t in D)
                for G,B,K in ((g,b,c),(padded,b+2,c+2)):
                    radius=len(matching(G))-K
                    M,_=match_sat(G,B,radius,engine)
                    assert (M is not None)==yes
                    C['padded_and_identity_yes' if yes else 'padded_and_identity_no']+=1
    for name in ('probe.log','probe_more.log'):
        for row in Path(name).read_text(encoding='utf8').splitlines():
            n,h,k,status,it,edges=row.split(' ',5)
            assert status=='SAT'
            n=int(n)
            g=nx.Graph()
            g.add_nodes_from(range(2*n))
            g.add_edges_from(literal_eval(edges))
            # Exact simple paths, independently search ALL size <= n-1 matchings.
            assert match_sat(g,n-1,n-2,engine)[0] is not None
            C['probe_positive']+=1
    for H in labelled(5):
        k=3
        g,L,b,r,c=reduction(H,k)
        has=any(all(H.has_edge(x,y) for x,y in combinations(U,2)) for U in combinations(H,k))
        I,_=is_sat(g,L,b,r,engine)
        assert (I is None)==has
        C['triangle' if has else 'triangle_free']+=1
    print(engine.__name__,dict(C),flush=True)

if __name__=='__main__':
    assert __debug__
    for engine in (Cadical195,Glucose4):
        check(engine)
    print('PASS')
