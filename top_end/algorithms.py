"""Top-end decision algorithms. Vertices are integers. An edge is a sorted pair."""
from collections import defaultdict, deque
from itertools import combinations
import networkx as nx

def edge(x,y):
    return (min(x,y),max(x,y))

def matching(g,score=lambda e:0):
    h=nx.Graph()
    h.add_nodes_from(g)
    h.add_weighted_edges_from((x,y,score(edge(x,y))) for x,y in g.edges)
    return frozenset(edge(x,y) for x,y in nx.max_weight_matching(h,maxcardinality=True))

def allowed(g,F):
    return {edge(x,y) for x,y in g.edges if edge(x,y) in F or
            len(matching(g.subgraph(set(g)-{x,y})))==len(F)-1}

def overlap(g,M):
    return len(matching(g,lambda e:int(e in M)) & M)

def general_one(g,F=None):
    if F is None:
        F=matching(g)
    A=allowed(g,F)
    h=g.copy()
    h.remove_edges_from(A)
    return len(F)>0 and len(matching(h))>=len(F)-1

def bip_cost(g,L,M):
    mate={a:b for e in M for a,b in [e,e[::-1]]}
    dist={x:0 for x in L if x not in mate}
    q=deque(dist)
    while q:
        x=q.popleft()
        for y in g[x]:
            if y not in mate:
                return 1+dist[x]
            z=mate[y]
            if z not in dist:
                dist[z]=dist[x]+1
                q.append(z)
    return float('inf')

def peel(g,L,out=()):
    """Maximal path after deleting out, isolates and initial duplicate leaves."""
    V=set(g)-{v for e in out for v in e}
    adj={x:set(g[x]) & V for x in V}
    seen=set()
    for x,N in adj.items():
        if not N:
            V.remove(x)
        elif len(N)==1:
            y=next(iter(N))
            if y in seen:
                V.remove(x)
            seen.add(y)
    rows,cols=V & L,V-L
    if not rows or len(rows)!=len(cols):
        return None
    d={x:len(adj[x]&cols) for x in rows}
    ones={x for x in rows if d[x]==1}
    prev=None
    M=set(out)
    while rows:
        if len(ones)!=1:
            return None
        x=ones.pop()
        rows.remove(x)
        y=next(y for y in adj[x] if y in cols)
        cols.remove(y)
        if prev is not None:
            if prev not in adj[x]:
                return None
            M.add(edge(x,prev))
        prev=y
        for z in adj[y]:
            if z in rows:
                d[z]-=1
                if d[z]==1:
                    ones.add(z)
                if not d[z]:
                    return None
    return frozenset(M)

def peeling(g,L,n,c):
    E=[edge(x,y) for x,y in g.edges]
    for j in range(min(n,c)):
        for out in combinations(E,j):
            if len({v for e in out for v in e})!=2*j:
                continue
            M=peel(g,L,out)
            if M is not None and len(M)==n-1 and bip_cost(g,L,M)>n-c:
                return True
    return False

def all_matchings(g,vertices=None):
    """Branch on a vertex, including the possibility that it is exposed."""
    if vertices is None:
        vertices=set(g)
    if not vertices:
        yield frozenset()
        return
    x=min(vertices)
    rest=vertices-{x}
    yield from all_matchings(g,rest)
    for y in rest.intersection(g[x]):
        for M in all_matchings(g,rest-{y}):
            yield M | {edge(x,y)}

def top_bip(g,c,F=None,*,general=False):
    """One below maximum. With general=True, parameterize by nonforced pairs."""
    if F is None:
        F=matching(g)
    n=len(F)
    if n==0:
        return False
    A=allowed(g,F)
    D=defaultdict(int)
    for x,y in A:
        D[x]+=1
        D[y]+=1
    fixed={e for e in F if D[e[0]]==D[e[1]]==1}
    B=F-fixed
    if not general and len(B)>3*(c-1)+2:
        return False
    core={x for e in B for x in e}
    twins=defaultdict(list)
    for x in set(g)-{v for e in F for v in e}:
        key=frozenset(g[x])
        if key and len(twins[key])<len(core):
            twins[key].append(x)
    keep=core.union(*(set(t) for t in twins.values()))
    h=nx.Graph()
    h.add_edges_from(e for e in A-fixed if set(e)<=keep)
    for J in all_matchings(h):
        if len(J)>=n:
            continue
        price=overlap(g,J)
        if price>=c:
            continue
        K=g.copy()
        K.remove_nodes_from(x for e in J for x in e)
        K.remove_edges_from(A-fixed)
        need=n-1-len(J)
        # Exact size matters even on the four-vertex path.
        old=list(K)
        nxt=max(g)+1
        for x in range(nxt,nxt+len(K)-2*need):
            K.add_node(x)
            K.add_edges_from((x,y) for y in old)
        U=matching(K,lambda e:-int(e in fixed))
        if 2*len(U)==len(K) and price+len(U & fixed)<c:
            return True
    return False

def small_beta(g,c,F=None):
    if F is None:
        F=matching(g)
    n=len(F)
    cover={v for e in F for v in e}
    keep=set(cover)
    counts=defaultdict(int)
    for v in set(g)-cover:
        key=frozenset(g[v])
        if counts[key]<n+2:
            keep.add(v)
            counts[key]+=1
    h=g.subgraph(keep)
    return min(len(M) for M in all_matchings(h) if no_short(h,M,n-c))

def no_short(g,M,r):
    # Minimum number of fresh edges in a matching of size |M|+1.
    # Pad with universal independent vertices to require exactly this size.
    p=len(g)-2*(len(M)+1)
    if p<0:
        return True
    h=g.copy()
    nxt=max(g,default=-1)+1
    for x in range(nxt,nxt+p):
        h.add_node(x)
        h.add_edges_from((x,y) for y in g)
    P=matching(h,lambda e:int(e in M))
    return 2*len(P)<len(h) or len(M)+1-len(P & M)>r

def nb(g,S):
    return {w for v in S for w in g[v]}

def small_opt(g,D):
    """Smallest maximum-deficiency set in D by a capacitated closure cut."""
    H=nx.DiGraph()
    s,t=object(),object()
    p=len(g)+1
    H.add_nodes_from((s,t))
    for x in D:
        H.add_edge(s,x,capacity=p-1)
        for y in g[x]:
            H.add_edge(x,y,capacity=p*p)
            H.add_edge(y,t,capacity=p)
    return nx.minimum_cut(H,s,t)[1][0] & D

def hall(g,U,Y,r):
    """No gain using at most r new vertices from U, with neighbors in Y."""
    for W in combinations(sorted(U),min(len(U),r)):
        K=g.subgraph(Y|set(W))
        if len(nx.bipartite.maximum_matching(K,top_nodes=set(W)))<2*len(W):
            return False
    return True

def independent_beta(g,L,c,F=None):
    if F is None:
        F=matching(g)
    a=len(g)-len(F)
    r=a-c
    assert r>=1
    if a<2*c:
        ids=dict(zip(g,range(len(g))))
        allI=[{x for x in g if mask>>ids[x]&1} for mask in range(1<<len(g))
              if all((mask>>ids[x]&1)+(mask>>ids[y]&1)<2 for x,y in g.edges)]
        return min(len(I) for I in allI if not any(len(J)>len(I) and len(J-I)<=r for J in allI))
    ans=a
    for X in (L,set(g)-L):
        Y=set(g)-X
        q=len(X)-r
        if q<=0:
            continue
        labels=sorted(X)
        blocks=[set(labels[i*q:(i+1)*q]) for i in range(c)]
        if len(X)<c*q:
            blocks=list(map(set,combinations(labels,q)))
        for Z in blocks:
            T=small_opt(g,X-Z)
            if len(T)>=c:
                continue
            B=Y-nb(g,T)
            if len(T)+len(B)>=ans:
                continue
            if hall(g,X-T,B,r) and hall(g,Y-B,T,r):
                ans=len(T)+len(B)
    return ans
