"""Matching components with binary PM choices. Tests also cover the general fallback."""
from itertools import product
from collections import Counter
from random import Random
from common import nx
from verify_components import exact
from verify_cut import matching,bundle


def candidates(L,R,E):
    if not L:
        yield {}
        return
    i=L[0]
    for j in R:
        if (i,j) in E:
            for rest in candidates(L[1:],R-{j},E):
                yield {i:j,**rest}


def decision(L,R,E,x,y,stats):
    if (x,y) in E:
        return False
    A={j for i,j in E if i==x}
    B={i for i,j in E if j==y}
    I,J=set(L)-{x},set(R)-{y}
    H={(i,j) for i,j in E if i in I and j in J and not (i in B and j in A)}
    P=matching(I,J,H)
    if P is None:
        return False
    ip={j:i for i,j in P.items()}
    G=nx.DiGraph()
    G.add_nodes_from(I)
    G.add_edges_from((i,ip[j]) for i,j in H)
    groups=[]
    parameter=0
    for S in nx.strongly_connected_components(G):
        deg=sum(G.out_degree(u) for u in S)-sum(1 for u in S for v in G[u] if v not in S)
        rank=deg-2*len(S)+1
        opts=list(candidates(sorted(S),{P[i] for i in S},H))
        assert len(opts)<=2**rank and (len(opts)<=2)==(rank<=1)
        if rank>=2:
            parameter+=rank
        groups.append([{(0,i) for i,j in M.items() if j in A}|
                       {(1,j) for i,j in M.items() if i in B} for M in opts])
    stats['parameter '+str(parameter)]+=1
    big=[G for G in groups if len(G)>2]
    other=[G if len(G)==2 else G*2 for G in groups if len(G)<=2]
    def bad(X):
        return any((0,i) in X and (1,j) in X for i,j in E)
    for case in product(*big):
        fixed=set().union(*case)
        if bad(fixed):
            continue
        D=nx.DiGraph()
        for i,X in enumerate(other):
            for a in range(2):
                D.add_node((i,a))
                if bad(fixed|X[a]):
                    D.add_edge((i,a),(i,1-a))
                for j,Y in enumerate(other[:i]):
                    for b in range(2):
                        if bad(X[a]|Y[b]):
                            D.add_edge((i,a),(j,1-b))
                            D.add_edge((j,b),(i,1-a))
        if all(all((i,1-a) not in S for i,a in S) for S in nx.strongly_connected_components(D)):
            return True
    return False


def main():
    stats=Counter()
    rng=Random(706)
    for n in range(1,7):
        V=list(range(n))
        off=[(i,j) for i,j in product(V,V) if i!=j]
        for t in range(1<<len(off) if n<=3 else 180):
            E={(i,i) for i in V}
            E.update(e for i,e in enumerate(off) if ((t>>i)&1 if n<=3 else rng.random()<0.47))
            expected=exact(V,E)
            for x,y in product(V,V):
                assert decision(V,V,E,x,y,stats)==(expected.get((x,y),0)>3)
                stats['tested']+=1
    print(dict(stats))
    for t in (2,3,6,12,24):
        s=Counter()
        assert not decision(*bundle(t),'x','y',s)
        assert s['parameter 0']==1
    print('five-edge bundles parameter zero, all reject')
    print('PASS')


if __name__=='__main__':
    main()
