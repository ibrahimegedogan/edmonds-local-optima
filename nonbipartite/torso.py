"""Exact finite-state elimination. Small experiments use min-fill as the ordering heuristic.
The width guarantee in the report uses a bounded-width decomposition instead."""
from itertools import chain
from check import *

# A trace has a total length, a set of visible internal vertices, and a sorted tuple
# of disjoint segments (endpoint, endpoint, colour there, colour there). 1 = matched.
EMPTY=(0,frozenset(),())
BASE=frozenset([EMPTY])
IDENTITY={(frozenset(),BASE)}


def merge(t,s,L):
    if not t[0]:
        return s
    if not s[0]:
        return t
    if t[0]+s[0]>L:
        return None
    if t[1]&s[1]:
        return None
    busy=set(t[1]|s[1])
    arcs=list(t[2])
    if any(a in busy or b in busy for a,b,_,_ in arcs):
        return None
    for a,b,c,d in s[2]:
        if a in busy or b in busy:
            return None
        rest=[]
        for i,j,p,q in arcs:
            if j==a or j==b:
                i,j,p,q=j,i,q,p
            if i==a:
                if p==c or j==b:
                    return None
                busy.add(i)
                a,c=j,q
            elif i==b:
                if p==d or j==a:
                    return None
                busy.add(i)
                b,d=j,q
            else:
                rest.append((i,j,p,q))
        if a>b:
            a,b,c,d=b,a,d,c
        arcs=rest+[(a,b,c,d)]
    return t[0]+s[0],frozenset(busy),tuple(sorted(arcs))


def product(A,B,L,x,y):
    out=set()
    for m,t in A:
        for n,u in B:
            if m&n:
                continue
            family=set()
            bad=False
            for a in t:
                for b in u:
                    f=merge(a,b,L)
                    if f is None:
                        continue
                    if any(i==x and j==y and p==q==0 for i,j,p,q in f[2]):
                        bad=True
                        break
                    family.add(f)
                if bad:
                    break
            if not bad:
                out.add((m|n,frozenset(family)))
    return out


def forget(A,v):
    ans=set()
    for m,family in A:
        if v not in m:
            continue
        reduced=frozenset((l,z-{v},arcs) for l,z,arcs in family
                          if all(v!=i and v!=j for i,j,_,_ in arcs))
        ans.add((m-{v},reduced))
    return ans


def decide(g,x,y,k,external=(),stats=None):
    """Here g is the induced core. An external factor chooses only the vertices it covers."""
    x,y=edge(x,y)
    if y in g[x]:
        return False
    L=2*k-1
    factors=[]
    skeleton=g.copy()
    for u,v in g.edges:
        i,j=edge(u,v)
        t=set()
        for colour in range(1 if x in (i,j) or y in (i,j) else 2):
            t.add((frozenset((i,j) if colour else ()),
                   BASE|{(1,frozenset(),((i,j,colour,colour),))}))
        factors.append(({i,j},t))
    for scope,possibilities in external:
        if not possibilities:
            return False
        factors.append((scope,{(m,BASE) for m in possibilities}))
        skeleton.add_edges_from(combinations(scope,2))
    while len(skeleton)>2:
        def weight(v):
            n=skeleton[v]
            return sum(j not in skeleton[i] for i,j in combinations(n,2)),len(n),v
        v=min(set(skeleton)-{x,y},key=weight)
        bag=set(skeleton[v])
        skeleton.remove_node(v)
        skeleton.add_edges_from(combinations(bag,2))
        work=[t for scope,t in factors if v in scope]
        factors=[(s,t) for s,t in factors if v not in s]
        t=IDENTITY
        for f in sorted(work,key=len):
            t=product(t,f,L,x,y)
            if not t:
                return False
        if stats is not None:
            stats["max_front"]=max(stats["max_front"],len(bag))
            stats["max_table"]=max(stats["max_table"],len(t))
        t=forget(t,v)
        if not t:
            return False
        factors.append((bag,t))
    t=IDENTITY
    for scope,f in factors:
        t=product(t,f,L,x,y)
    return bool(t)


def path_core(g,x,y,k):
    S={x,y}
    for p in nx.all_simple_paths(g,x,y,cutoff=2*k-1):
        if len(p)%2==0:
            S.update(p)
    return S


def signatures(g,S,x,y,stats):
    outside=set(g)-S
    for K in nx.connected_components(g.subgraph(outside)):
        boundary=set(chain.from_iterable(g[u] for u in K))&S
        T=sorted(boundary-{x,y})
        if stats is not None:
            stats["components"]+=1
            stats["max_ports"]=max(stats["max_ports"],len(boundary))
        allowed=[]
        for r in range(len(K)%2,len(T)+1,2):
            for U in combinations(T,r):
                h=g.subgraph(K|set(U)).copy()
                h.remove_edges_from(combinations(U,2))
                if pm(h):
                    allowed.append(frozenset(U))
        yield set(T),allowed


def prescribed(g,x,y,k,stats=None):
    if y in g[x]:
        return False
    S=path_core(g,x,y,k)
    return decide(g.subgraph(S).copy(),x,y,k,signatures(g,S,x,y,stats),stats)


def localized(g,y,k,parts=None,stats=None):
    d,a,c=parts if parts is not None else ge(g,y)
    if d-set(nx.single_source_shortest_path_length(g,y,cutoff=2*k-1)):
        return True
    h=g.subgraph(d|a|{y}).copy()
    return any(decide(h,x,y,k,stats=stats) for x in sorted(d))

