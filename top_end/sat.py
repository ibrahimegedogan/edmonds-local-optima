"""Independent SAT searches. No endpoints or desired candidate are fixed."""
from itertools import combinations
from collections import Counter
import random
import networkx as nx, pysat
from pysat.solvers import Cadical195,Glucose4
from pysat.formula import IDPool
from pysat.card import CardEnc
from verify import direct, labelled, independent
from algorithms import edge,independent_beta

def cap(s,p,lits,k):
    if k<0:
        s.add_clause([])
    elif k<len(lits):
        s.append_formula(CardEnc.atmost(lits,k,vpool=p))

def match_sat(g,b,r,engine):
    p=IDPool()
    X={edge(x,y):p.id(('m',edge(x,y))) for x,y in g.edges}
    free={x:p.id(('f',x)) for x in g}
    paths=0
    with engine() as s:
        cap(s,p,list(X.values()),b)
        for x in g:
            lits=[free[x]]+[X[edge(x,y)] for y in g[x]]
            s.add_clause(lits)
            cap(s,p,lits,1)
        def dfs(P):
            nonlocal paths
            d=len(P)-1
            if d%2 and P[0]<P[-1]:
                paths+=1
                s.add_clause([-free[P[0]],-free[P[-1]]] +
                    [-X[edge(P[i],P[i+1])] for i in range(1,d,2)])
            if d<2*r-1:
                for y in g[P[-1]]:
                    if y not in P:
                        dfs(P+[y])
        for x in g:
            dfs([x])
        if not s.solve():
            return None,paths
        model=set(s.get_model())
        return frozenset(e for e in X if X[e] in model),paths

def is_sat(g,L,b,r,engine):
    """Lazy SAT with a second SAT search for an arbitrary legal improvement."""
    p=IDPool()
    X={x:p.id(x) for x in g}
    rounds=0
    with engine() as outer:
        cap(outer,p,list(X.values()),b)
        for x,y in g.edges:
            outer.add_clause([-X[x],-X[y]])
        for x in g: # domination follows from the one-add move
            outer.add_clause([X[x]]+[X[y] for y in g[x]])
        for shore in (L,set(g)-L):
            if len(shore)>b: # this larger independent set must cost more than r
                cap(outer,p,[X[x] for x in shore],len(shore)-r-1)
        while outer.solve():
            rounds+=1
            model=set(outer.get_model())
            I={x for x in g if X[x] in model}
            assert len(I)<=b and not g.subgraph(I).number_of_edges()
            with engine() as inner:
                pool=IDPool()
                J={x:pool.id(x) for x in g}
                for x,y in g.edges:
                    inner.add_clause([-J[x],-J[y]])
                cap(inner,pool,[-J[x] for x in g],len(g)-len(I)-1)
                cap(inner,pool,[J[x] for x in g if x not in I],r)
                if not inner.solve():
                    return I,rounds
                w=set(inner.get_model())
                A={x for x in g if J[x] in w}
                assert len(A)>len(I) and len(A-I)<=r
            # Every future candidate disjoint from S needs >= |S| neighbors in it.
            S=A-I
            N={y for x in S for y in g[x]}
            clause=[X[x] for x in S]
            if len(N)<len(S):
                outer.add_clause(clause)
            else:
                for row in CardEnc.atmost([-X[y] for y in N],len(N)-len(S),vpool=p).clauses:
                    outer.add_clause(clause+row)
    return None,rounds

def reduction(H,k):
    assert k>=3
    c=k+k*(k-1)//2
    d=k+1
    v=max(len(H),2*c+d+1)
    E=sorted(H.edges)
    n=v+len(E)
    L=set(range(n))
    g=nx.Graph()
    g.add_nodes_from(range(2*n-d))
    for i,(x,y) in enumerate(E):
        g.add_edges_from((u,n+i) for u in (x,y,v+i))
    g.add_edges_from((x,y) for x in L for y in range(n+len(E),2*n-d))
    return g,L,n-d,n-c,c

def hardness(engine,stats):
    rng=random.Random(3304)
    for k in (3,4,5):
        Hs=list(labelled(4)) if k==3 else []
        Hs.extend([nx.complete_graph(k),nx.empty_graph(k+3),nx.complete_bipartite_graph(k,k)])
        for i in range(14):
            H=nx.Graph()
            H.add_nodes_from(range(k+2))
            H.add_edges_from(e for e in combinations(H,2) if rng.random()<.63)
            Hs.append(H)
        for H in Hs:
            yes=not any(H.subgraph(U).number_of_edges()==k*(k-1)//2 for U in combinations(H,k))
            g,L,b,r,c=reduction(H,k)
            assert len(nx.bipartite.maximum_matching(g,top_nodes=L))==2*b
            I,rounds=is_sat(g,L,b,r,engine)
            assert (I is not None)==yes,(k,H.edges,I)
            if yes:
                assert I==set(g)-L
            stats['no_clique_yes' if yes else 'clique_no']+=1
            stats['outer_models']+=rounds

def check(engine):
    stats=Counter()
    graphs=[g for g in nx.graph_atlas_g() if len(g)>=2]
    for n in (8,10):
        g=nx.path_graph(n)
        graphs.extend([g,nx.cycle_graph(n)])
        h=g.copy()
        h.add_edges_from([(0,2),(n-1,n-3)])
        graphs.append(h)
    rng=random.Random(7831)
    for i in range(90):
        g=nx.path_graph(8)
        g.add_edges_from(e for e in combinations(g,2) if rng.random()<.16)
        graphs.append(g)
    for g in graphs:
        D=dict(direct(g))
        n=max(map(len,D))
        if n<2:
            continue
        stats['graphs']+=1
        if not nx.is_bipartite(g):
            stats['nonbip']+=1
        else:
            L={x for x,col in nx.bipartite.color(g).items() if col}
            a=len(g)-n
            for c,opt in enumerate(independent(g),1):
                for b in (opt-1,opt):
                    I,_=is_sat(g,L,b,a-c,engine)
                    assert (I is not None)==(opt<=b)
                    stats['is_controls']+=1
        for r in range(1,n):
            beta=min(len(M) for M,t in D.items() if t>r)
            for b in sorted({beta-1,min(beta,n-1),n-1}):
                M,paths=match_sat(g,b,r,engine)
                assert (M is not None)==(beta<=b),(g.edges,b,r,beta)
                if M is not None:
                    assert D[M]>r and len(M)<=b
                stats['match_yes' if M is not None else 'match_no']+=1
                stats['path_clauses']+=paths
                if r==1:
                    stats['input_c_matching']+=1
                if r==3 and b==n-1:
                    stats['r3_bound']+=1
    print(engine.__name__,'unrestricted controls',dict(stats),flush=True)
    stats=Counter()
    hardness(engine,stats)
    print(engine.__name__,'complement Clique reduction',dict(stats),flush=True)
    assert stats['no_clique_yes'] and stats['clique_no']

if __name__=='__main__':
    assert __debug__
    print('python-sat',pysat.__version__)
    for solver in (Cadical195,Glucose4):
        check(solver)
    print('PASS')
