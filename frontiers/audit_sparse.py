"""Property checks and two-backend SAT probes. Bipartite shores are namespaced."""
from itertools import combinations
from collections import defaultdict
from math import comb
from common import Model, nx, graph, check_matching


def contains_K33(G,L):
    # Of any three rows at least one is outside the two largest rows.
    # Count triples only from those smaller rows and test the two hubs
    # by membership. This avoids materializing triples of a giant star.
    choices=[sorted(A,key=G.degree,reverse=True) for A in (L,set(G)-L)]
    side=min(choices,key=lambda X:sum(comb(G.degree(u),3) for u in X[2:]))
    counts=defaultdict(int)
    for u in side[2:]:
        for triple in combinations(sorted(G[u]),3):
            counts[triple]+=1
            if counts[triple]+sum(all(x in G[h] for x in triple) for h in side[:2])>=3:
                return True
    return False


def arboricity(G,d):
    # Nash-Williams. Peel vertices of degree <=a repeatedly. A violating set
    # survives this deletion. Maximize |E(S)|-a|S| using anchored closure cuts.
    if not G.size():
        return 0
    if nx.is_forest(G):
        return 1
    # The maximum-degree bound is tight on regular graphs. On s vertices
    # use min(s(s-1),s*Delta)/2 <= (s-1)(Delta+1)/2.
    if nx.is_regular(G):
        return (d+2)//2
    for a in range(2,d):
        H=nx.k_core(G,k=a+1)
        if not H:
            return a
        if H.size()>a*(len(H)-1):
            continue
        net=nx.DiGraph()
        big=H.size()+a*len(H)+1
        for i,(u,v) in enumerate(H.edges):
            net.add_edge('in',i,capacity=1)
            for t in (u,v):
                net.add_edge(i,('v',t),capacity=big)
                net.add_edge(('v',t),'out',capacity=a)
        for u in H:
            net.add_edge('in',('v',u),capacity=big)
            cut=nx.minimum_cut_value(net,'in','out')
            net.remove_edge('in',('v',u))
            if cut<H.size()+a:
                break
        else:
            return a
    return d


def facts(L,R,E):
    assert len(set(L))==len(set(R))==len(L)==len(R)
    G=graph(L,R,E)
    assert len(G)==len(L)+len(R) and nx.is_bipartite(G)
    left={(0,x) for x in L}
    pm=len(nx.bipartite.maximum_matching(G,top_nodes=left))==len(G)
    d=max(nx.core_number(G).values(),default=0)
    # In a simple bipartite input two common neighbors certify exact girth 4.
    seen=set()
    g=None
    for u in sorted(left,key=G.degree):
        for pair in combinations(sorted(G[u]),2):
            if pair in seen:
                g=4
                break
            seen.add(pair)
        if g:
            break
    if g is None:
        g=nx.girth(G)
    k33=g==4 and contains_K33(G,left)
    a=arboricity(G,d)
    return (len(L),len(E),max(dict(G.degree()).values(),default=0),g,d,a,k33,pm,
            nx.check_planarity(G)[0],nx.is_connected(G))


def concrete(tag,data,k,expected=None,show=False):
    L,R,E=data[:3]
    print(tag,'facts',facts(L,R,E))
    m=Model()
    m.witness(L,R,E,k)
    if m.solve(tag+' k='+str(k),expected) and show:
        pairs=[e for e,z in m.M.items() if z in m.values]
        omit=[(u,v) for u,v in pairs if not (u.startswith('r') and v=='c'+u[1:])]
        print(' endpoints and cost',check_matching(L,R,E,pairs),'non-default edges',omit)
    return m
