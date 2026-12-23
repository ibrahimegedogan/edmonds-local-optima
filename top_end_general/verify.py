"""Enumeration oracle with simple augmentations, no overlap assumptions."""
from structure import *
from examples import *
from itertools import combinations
from collections import Counter
from pathlib import Path
import platform,pysat

def matchings(g,V):
    if not V:
        yield frozenset()
        return
    x=min(V)
    yield from matchings(g,V-{x})
    for y in sorted(set(g[x])&V):
        for rest in matchings(g,V-{x,y}):
            yield rest|{edge(x,y)}

def cost(g,M):
    mate={x:y for e in M for x,y in (e,e[::-1])}
    best=len(g)+1
    def search(x,used,d):
        nonlocal best
        if d>=best:return
        for y in g[x]:
            if y in used:continue
            if y not in mate:
                best=d+1
            elif mate[y] not in used:
                search(mate[y],used|{y,mate[y]},d+1)
    for x in set(g)-set(mate):
        search(x,{x},0)
    return best

def isbrick(g):
    return (len(g)>=4 and len(g)%2==0 and nx.node_connectivity(g)>=3 and
            all(2*len(mm(without(g,p)))==len(g)-2 for p in combinations(g,2)))

def classes(g,n,Ms,ell,A,cnt):
    if n<2:return
    R=max(d for m,d in zip(Ms,ell) if len(m)==n-1)
    ok=[M for M,d in zip(Ms,ell) if len(M)==n-1 and d>=n-1]
    if R!=n-1:return
    flags={'exact'}
    if not nx.is_bipartite(g): flags.add('nonbip')
    if 2*n==len(g):
        flags.add('PM')
        if len(A)==g.number_of_edges() and nx.is_connected(g): flags.add('covered')
        if isbrick(g): flags.add('brick')
    else:
        flags.add("deficient")
        if any(len(D)>1 for D in ge(g,n)[0]):flags.add("nontrivialD")
    if any(len(A&M)>=2 for M in ok):flags.add("multi")
    if all(len(A&M)>=2 for M in ok):flags.add("needmulti")
    cnt.update(flags)

def verify(g,stats,counts,cat,roots=True):
    Ms=list(matchings(g,set(g)))
    n=max(map(len,Ms))
    ell=[cost(g,M) for M in Ms]
    Fs=[M for M in Ms if len(M)==n]
    A=frozenset().union(*Fs)
    counts.update(graphs=1,matchings=len(Ms),nonbip=int(not nx.is_bipartite(g)))
    classes(g,n,Ms,ell,A,cat)
    if not n:
        assert structural(g,1,stats) is None
        return
    for m,d in zip(Ms,ell):
        if len(m)==n-1:
            assert d==n-max(len(m&F) for F in Fs)
            assert (d>=n-1)==all(not (e in F and f in F) for e,f in combinations(m&A,2) for F in Fs)
    for c in range(1,n+1):
        r=n-c
        beta=min(len(M) for M,d in zip(Ms,ell) if d>r)
        W=structural(g,c,stats)
        assert (W is not None)==(beta<n),(sorted(g.edges),c,beta,W)
        if W is not None: assert cost(g,W)>r
        if n>=2*c-1:assert beta==n-int(W is not None)
        if 2*n==len(g) and roots:
            for u in g:
                good=any(len(m)==n-1 and d>r and u not in nodes(m) for m,d in zip(Ms,ell))
                assert good==(root(g,u,set(g),c-1,c-1,stats) is not None)
                counts['roots']+=1
        counts['checks']+=1
        counts['positive']+=int(beta<n)

def far_bound():
    checked=0
    for g in nx.graph_atlas_g():
        if not len(g)%2 or len(mm(g))*2!=len(g)-1:continue
        Ms=list(perfect(g,set(g)-{0}))
        near={x:list(perfect(g,set(g)-{x})) for x in g}
        for z in g:
            for w in near[z]:
                f=[max(len(B&w) for B in group) for group in near.values() if group]
                for h in range(len(w)+1):
                    assert sum(x<=h for x in f)<=2*(h+1)
                    checked+=1
    return checked

if __name__=="__main__":
    assert __debug__
    print('versions',platform.python_version(),nx.__version__,pysat.__version__)
    for name,gs in [('atlas',nx.graph_atlas_g()),
                    ('extra',[g for _,g in targeted() if len(g)<=10]+[g for _,g in seeded() if len(g)<=10])]:
        stats,counts,cat=Counter(),Counter(),Counter()
        for g in gs:verify(g,stats,counts,cat,roots=(name=='atlas'))
        print(name,dict(sorted(counts.items())),dict(sorted(cat.items())),dict(sorted(stats.items())))
        if name=='atlas':assert counts['graphs']==1253
    print('exposure bound',far_bound())
    print("PASS")
