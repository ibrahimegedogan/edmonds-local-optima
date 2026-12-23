"""Orbit representatives for heavier checks and extra obstruction tests."""
from itertools import combinations, permutations
import networkx as nx
from algorithms import (edge,top_bip,matching,small_beta,independent_beta,overlap,
                        peel,bip_cost)
from verify import direct,independent
from sat import match_sat,Cadical195,Glucose4

def orbits():
    for a,b in ((3,5),(4,4)):
        seen=set()
        perms=list(permutations(range(a)))
        tables=[[sum(1<<p[i] for i in range(a) if mask>>i&1)
                 for mask in range(1<<a)] for p in perms]
        for x in range(1<<(a*b)):
            W=tuple(sorted((x>>(j*a))&((1<<a)-1) for j in range(b)))
            if W in seen:
                continue
            seen.update(tuple(sorted(tab[u] for u in W)) for tab in tables)
            g=nx.Graph()
            g.add_nodes_from(range(a+b))
            g.add_edges_from((i,j+a) for j in range(b) for i in range(a) if W[j]>>i&1)
            yield g,set(range(a))

def more():
    count=0
    checks=0
    for g,L in orbits():
        count+=1
        D=direct(g)
        F=matching(g)
        n=len(F)
        for c in range(1,n):
            beta=min(len(M) for M,t in D if t>n-c)
            assert top_bip(g,c,F)==(beta<n)
            assert (n-int(beta<n) if n>=2*c-1 else small_beta(g,c,F))==beta
            checks+=1
        for c,beta in enumerate(independent(g),1):
            assert independent_beta(g,L,c,F)==beta
    print('3x5 and 4x4 ordered-shore orbit representatives',count,'matching thresholds',checks)

def chords():
    # No forward jump. Every isolated same-parity pair passes.
    for t in range(2,5):
        g=nx.path_graph(2*t)
        M={(i,i+1) for i in range(1,2*t-1,2)}
        E=[(i,j) for i,j in combinations(g,2) if j>i+1 and (i%2 or j%2==0)]
        for r in range(3,len(E)+1):
            for A in combinations(E,r):
                if any(i<=k<j<=l and (i<k or j<l)
                       for i,j in A if i%2==j%2==0 for x,y in A if x%2==y%2==1
                       for k,l in [(x-1,y-1)]):
                    continue
                h=g.copy()
                h.add_edges_from(A)
                if overlap(h,M):
                    assert t==4 and r==3
                    assert dict(direct(h))[frozenset(M)]<t
                    print('First three-chord example, order',2*t,'chords',A)
                    return
    raise AssertionError

def twins():
    for x in range(2,7):
        # Bounded cover with enough leaves to force multiplicity capping.
        g=nx.Graph()
        g.add_edges_from((0,y) for y in range(1,16))
        g.add_edges_from((16+2*i,17+2*i) for i in range(x-1))
        c=x-1
        assert small_beta(g,c)==x
        for engine in (Cadical195,Glucose4):
            assert match_sat(g,x-1,1,engine)[0] is None
    print('Capped multiplicities checked against SAT')

def nonforced():
    num=0
    for g in nx.graph_atlas_g():
        if len(g)<4 or len(g)>6:
            continue
        D=direct(g)
        F=matching(g)
        n=len(F)
        for c in range(1,n):
            assert top_bip(g,c,F,general=True)==any(len(M)==n-1 and t>n-c for M,t in D)
            num+=1
    print('General nonforced-pair algorithm, atlas thresholds',num)

if __name__=='__main__':
    assert __debug__
    more()
    chords()
    twins()
    nonforced()
    print('PASS')
