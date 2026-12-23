"""Small union certificates for failure of one-sided Hall, with independent tests."""
from itertools import combinations
from collections import Counter
import random
import networkx as nx
from algorithms import hall, nb
from verify import labelled

def pieces(U,deps,k):
    # deps[u] is None for an unmatched left vertex.
    def boundary(B):
        return frozenset(x for x in B if deps[x] is None or not deps[x]<=B)
    seen=set()
    def rec(Q):
        if Q in seen:
            return
        seen.add(Q)
        # Minimize (|U|+1)*boundary(B) - |B| subject to Q subset B.
        source,sink=object(),object()
        H=nx.DiGraph()
        p=len(U)+1
        inf=p**3
        for u in U:
            H.add_edge(source,u,capacity=inf if u in Q else 1)
            v=(u,'pay')
            H.add_edge(u,v,capacity=p)
            if deps[u] is None:
                H.add_edge(v,sink,capacity=inf)
            else:
                for w in deps[u]:
                    H.add_edge(v,w,capacity=inf)
        B=frozenset(nx.minimum_cut(H,source,sink)[1][0] & U)
        J=boundary(B)
        if len(J)>k:
            return
        yield B,J
        if len(J)<k:
            for x in J:
                if deps[x] is not None:
                    yield from rec(B | deps[x])
    for x in U:
        yield from rec(frozenset({x}))

def certificate(g,X,Y,r):
    # A positive answer means that Hall fails.
    h=g.subgraph(X|Y)
    m=nx.bipartite.maximum_matching(h,top_nodes=X)
    U=X-set(m)
    k=len(U)-1
    if k<0:
        return False
    while True:
        T=U | {m[y] for y in nb(h,U)}
        if T==U:
            break
        U=T
    q=len(U)-r
    if q<=0:
        return True
    deps={x:(set(h[m[x]])&U if x in m else None) for x in U}
    cand=set()
    for B,J in pieces(U,deps,k):
        if len(B)>=q:
            return True
        cand.add((B,J))
    # Enumerate short certificates here. The report uses pairwise label tests
    # to reduce this search to Multicolored Clique.
    for size in range(1,min(q,len(cand))+1):
        for sub in combinations(cand,size):
            if len(set().union(*(J for B,J in sub)))<=k and len(set().union(*(B for B,J in sub)))>=q:
                return True
    return False

def run():
    s=Counter()
    def one(g,X,Y):
        for r in range(1,len(X)+1):
            v=certificate(g,X,Y,r)
            assert v!=hall(g,X,Y,r),(sorted(g.edges),X,Y,r)
            s['fails' if v else 'holds']+=1
        s['graphs']+=1
    for a,b in [(3,3),(4,2),(4,3)]:
        for g in labelled(a,b):
            one(g,set(range(a)),set(range(a,a+b)))
    rng=random.Random(576)
    for i in range(520):
        X=set(range(7))
        Y=set(range(7,7+rng.randrange(2,8)))
        g=nx.Graph()
        g.add_nodes_from(X|Y)
        g.add_edges_from((x,y) for x in X for y in Y if rng.random()<.30)
        one(g,X,Y)
    print('Hall certificate checks',dict(s))
    print('PASS')

if __name__=='__main__':
    assert __debug__
    run()
