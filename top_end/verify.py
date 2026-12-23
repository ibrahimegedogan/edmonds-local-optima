"""Independent enumeration, exact simple paths, all thresholds and all witnesses."""
import random, sys
from collections import Counter
from itertools import combinations, product
import networkx as nx
from algorithms import (edge, general_one, small_beta, no_short, peeling, peel,
                        bip_cost, top_bip, independent_beta, matching, allowed, overlap)

def bits(S):
    while S:
        b=S&-S
        yield b.bit_length()-1
        S-=b

def direct(g):
    """Use bitsets and include/exclude edges. Does not call algorithms.all_matchings."""
    N=[sum(1<<y for y in g[x]) for x in g]
    E=sorted(edge(x,y) for x,y in g.edges)
    def visit(i,free,mate,M):
        yield frozenset(M),distance(free,mate)
        for j in range(i,len(E)):
            x,y=E[j]
            z=(1<<x)|(1<<y)
            if free&z==z:
                mate[x]=y
                mate[y]=x
                yield from visit(j+1,free^z,mate,M+[E[j]])
    def distance(free,mate):
        if free.bit_count()<2:
            return float('inf')
        best=float('inf')
        def dfs(x,used,d):
            nonlocal best
            if d>=best:
                return
            exits=N[x]&~used
            if exits&free:
                best=d
                return
            for y in bits(exits):
                z=mate[y]
                if not (used>>z&1):
                    dfs(z,used|(1<<y)|(1<<z),d+1)
        for x in bits(free):
            dfs(x,1<<x,1)
        return best
    return list(visit(0,(1<<len(g))-1,[None]*len(g),[]))

def independent(g):
    N=[sum(1<<y for y in g[x]) for x in g]
    I=[s for s in range(1<<len(g)) if all(not N[x]&s for x in bits(s))]
    a=max(map(int.bit_count,I))
    d={s:min(((u&~s).bit_count() for u in I if u.bit_count()==s.bit_count()+1),
             default=float('inf')) for s in I}
    return [min(s.bit_count() for s in I if d[s]>a-c) for c in range(1,a)]

def one(g,stats,full=True):
    g=nx.convert_node_labels_to_integers(g)
    D=direct(g)
    n=max(len(M) for M,t in D)
    Q=[M for M,t in D if len(M)==n]
    F=Q[0]
    A=set().union(*Q)
    stats.update(graphs=1,matchings=len(D),delta_max_seen=0)
    stats['delta_max_seen']=max(stats['delta_max_seen'],len(g)-2*n)
    if len(g) and not nx.is_connected(g):
        stats['disconnected']+=1
    if len(g)==2*n:
        stats['PM']+=1
    bi=nx.is_bipartite(g)
    if bi:
        stats['bipartite']+=1
        L={v for v,col in nx.bipartite.color(g).items() if col}
        if len(g)<=12:
            for c,b in enumerate(independent(g),1):
                assert independent_beta(g,L,c,F)==b,('independent',c,b)
                stats['independent_tests']+=1
    if n and full:
        assert allowed(g,F)==A
        assert general_one(g,F)==any(len(M)==n-1 and t==n for M,t in D)
        stats['c1']+=1
    for M,t in D:
        if len(M)==n:
            assert t==float('inf')
            continue
        assert (n-len(M))*t<=n
        if bi:
            assert t==bip_cost(g,L,M)
        if len(M)==n-1:
            assert t==n-max(len(N&M) for N in Q)
            assert (t==n)==M.isdisjoint(A)
            if bi:
                P=next(N for N in Q if len(N&M)==n-t)
                out=M&P
                assert peel(g,L,out)==M,('peel reconstruction',M,t,out)
                forced=set.intersection(*(set(N) for N in Q))
                assert n-len(forced)<=3*(n-t)+2
                stats['peel_reconstructions']+=1
        if full and (len(M)==n-1 or len(M)==n-2) and stats['graphs']%37==1:
            assert no_short(g,M,t-1) and not no_short(g,M,t)
            if len(M)==n-1:
                assert overlap(g,M)==n-t
            stats['weighted_checks']+=1
    for c in range(1,n):
        b=min(len(M) for M,t in D if t>n-c)
        yes=any(len(M)==n-1 and t>n-c for M,t in D)
        assert yes==(b<n)
        if n>=2*c-1:
            assert b==n-int(yes)
        elif full and (len(g)<10 or stats['graphs']%41==0):
            assert small_beta(g,c,F)==b
            stats['small_beta']+=1
        if bi:
            assert peeling(g,L,n,c)==yes,('peeling',n,c)
            if full:
                assert top_bip(g,c,F)==yes,('FPT',n,c)
                stats['fpt']+=1
        stats['matching_tests']+=1

def labelled(a,b=None):
    N=a if b is None else a+b
    E=list(combinations(range(a),2) if b is None else product(range(a),range(a,N)))
    for mask in range(1<<len(E)):
        g=nx.Graph()
        g.add_nodes_from(range(N))
        g.add_edges_from(E[j] for j in bits(mask))
        yield g

def random_cases(seed=420627):
    r=random.Random(seed)
    for i in range(600):
        n=r.randrange(3,7)
        g=nx.Graph()
        g.add_nodes_from(range(2*n))
        g.add_edges_from((v,v+1) for v in range(2*n-1))
        p=r.random()*.22
        g.add_edges_from((x,y) for x,y in combinations(range(2*n),2)
                         if (i%2 or (x+y)%2) and r.random()<p)
        yield g
    for i in range(210):
        n=r.randrange(2,6)
        g=nx.Graph()
        g.add_nodes_from(range(n+11))
        g.add_edges_from((x,x+n) for x in range(n))
        g.add_edges_from((x,y) for x,y in product(range(n),range(n,n+11)) if r.random()<.16)
        yield g
    for t in range(2,7):
        g=nx.path_graph(2*t)
        g.add_edges_from((1,2*t+i) for i in range(60))
        g.add_edges_from((2*t-2,2*t+i) for i in range(60,100))
        # Use the c=1 structural test separately on these graphs.
        assert peeling(g,{x for x in g if nx.bipartite.color(g)[x]},t,1)
        assert top_bip(g,1)
    print('Additional endpoint twin families, deficiency 100: 5 passed')

def pairs():
    count=0
    for t in range(2,9):
        for (i,j),(k,l) in product(combinations(range(t),2),repeat=2):
            g=nx.path_graph(2*t)
            g.add_edges_from([(2*i,2*j),(2*k+1,2*l+1)])
            M={(v,v+1) for v in range(1,2*t-1,2)}
            # Enumerate all PM completions independently.
            def pm(U):
                if not U:
                    yield 0
                    return
                x=min(U)
                for y in U.intersection(g[x]):
                    for d in pm(U-{x,y}):
                        yield d+int((x,y) in M)
            expected=k-i+l-j if i<=k<j<=l else 0
            assert max(pm(set(g)))==expected,(i,j,k,l)
            count+=1
    print('Isolated chord-pair checks:',count)

def batch(name,graphs,full=True):
    s=Counter()
    for g in graphs:
        try:
            one(g,s,full)
        except Exception:
            print(name,list(g),sorted(g.edges))
            raise
    print(name,dict(s),flush=True)

if __name__=='__main__':
    print('NetworkX',nx.__version__,'Python',sys.version.split()[0])
    assert __debug__
    if 'general' in sys.argv:
        for v in range(7):
            batch(f'all labelled n={v}',labelled(v))
    elif 'bip' in sys.argv:
        for a,b in ((1,5),(2,5),(3,4),(3,5),(4,4)):
            batch(f'all labelled {a}x{b}',labelled(a,b),full=(a*b<=12))
    else:
        pairs()
        batch('all unlabeled through 7',nx.graph_atlas_g())
        batch('seeded',random_cases())
    print('PASS')
