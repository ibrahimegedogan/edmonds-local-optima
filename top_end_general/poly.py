"""Deterministic c=2 solver. Only matching queries and bounded local choices.
Simple loopless graphs with nonnegative integer vertex labels.
No PM list construction, SAT, weighted-dual extraction or floating point.
"""
from structure import edge, mm, nodes, without, cap_twins, ge, nx, Counter
from itertools import combinations, product
from functools import lru_cache

def oracle(H,stats):
    @lru_cache(None)
    def pair(e,f):
        stats["pair_queries"]+=1
        if not H.has_edge(*e) or not H.has_edge(*f): return False
        if e==f: return True   # H is matching covered
        if set(e)&set(f): return False
        return 2*len(mm(without(H,e+f)))==len(H)-4
    def compatible(e,f):
        return pair(e,f) if e<=f else pair(f,e)
    return compatible

def boundary(H,S):
    return frozenset(edge(x,y) for x in S for y in H[x] if y not in S)

def tight_shores(H,compat,u,v):
    """Grow both assigned sides. Each binary decision reveals an edge
    of a forest. At most 16 decisions can cross the final cut."""
    V=frozenset(H)
    edges=sorted(edge(x,y) for x,y in H.edges)
    @lru_cache(None)
    def forced(e):
        return {f for f in edges if e!=f and compat(e,f)}
    stack=[(frozenset([u]),frozenset([v]))]
    while stack:
        S,T=stack.pop()
        while True:
            cut={edge(x,y) for x in S for y in H[x] if y in T}
            if (len(cut)>16 or len(nodes(cut)&S)>4 or len(nodes(cut)&T)>4):break
            eq=set().union(*(forced(e) for e in cut))
            if eq&cut:break
            a=S|{x for e in eq if S.intersection(e) for x in e}
            b=T|{x for e in eq if T.intersection(e) for x in e}
            if a&b:break
            if (a,b)!=(S,T):
                S,T=a,b
                continue
            assigned=S|T
            if assigned==V:
                if len(S)%2 and min(len(S),len(T))>1:yield S
            else:
                x=next(x for y in sorted(assigned) for x in H[y] if x not in assigned)
                stack.extend(((S|{x},T),(S,T|{x})))
            break

def chain(K,H,compat,u,v,choice,need,stats):
    V=frozenset(K)
    adj={x:set() for x in K}
    for x,y in choice:
        adj[x].add(y)
        adj[y].add(x)
    def local(R,L=()):
        if not R:
            yield L
            return
        x=min(R,key=lambda a:(len(adj[a]&R),a))
        for y in sorted(adj[x]&R):
            e=edge(x,y)
            if not any(compat(e,f) for f in L):
                yield from local(R-{x,y},L+(e,))
    empty=frozenset()
    mid=sorted(tight_shores(H,compat,u,v),key=len) if len(V)>12 else []
    stats["calls"]+=1
    stats["cuts"]+=len(mid)
    shores=[empty]+mid+[V]
    dp={empty:{empty:0}}
    for i,T in enumerate(shores[1:],1):
        border=boundary(H,T)
        new={}
        for j in range(i):
            S=shores[j]
            if not dp[S] or not S<T or len(T-S)>12:continue
            for L in local(T-S-{u,v}):
                reward=sum(choice[e] for e in L)
                for old,w in dp[S].items():
                    if any(compat(e,f) for e in old for f in L): continue
                    value=w+reward
                    if T==V and value==need:
                        stats["chain" if S else "direct"]+=1
                        return True
                    hits=old.union(L)
                    state=frozenset(f for f in border if any(compat(f,e) for e in hits))
                    new[state]=max(value,new.get(state,-1))
        stats["states"]+=len(new)
        dp[T]=new
    return False

def small_allowed(g,n,A,restricted):
    """Enumerate allowed subsets of a bounded region. For the test harness an
    unrestricted SAT solver is unnecessary, even in this branch."""
    H=g.copy()
    H.remove_edges_from(A)
    bound=n-1
    @lru_cache(None)
    def ext(e,f):
        return len(mm(without(g,set(e)|set(f))))==n-2
    stack=[(set(g),sorted(restricted),0)]
    while stack:
        V,E,t=stack.pop()
        if t+len(mm(H.subgraph(V)))>=bound:return True
        if t==bound or not E or t+len(V)//2<bound:continue
        e=E[0]
        stack.append((V,E[1:],t))
        stack.append((V-set(e),[f for f in E[1:] if not set(e)&set(f) and not ext(e,f)],t+1))
    return False

def component_case(P,real,J,allowed,n,stats):
    """P is the PM completion. J is a component in the always-covered part."""
    X=set(P)-J
    R=P.subgraph(X).copy()
    r=max(P)+1
    R.add_node(r)
    R.add_edges_from((r,y) for x in J for y in P[x] if y in X)
    parts,_,_=ge(R,len(X)//2)
    D=next(d for d in parts if r in d)
    U=(set(D)-{r})|J
    outside=set(P)-U
    pockets=[set(p) for p in nx.connected_components(P.subgraph(U-J))]
    H=nx.Graph()
    H.add_nodes_from(J)
    H.add_edges_from(e for e in allowed if set(e)<=J)
    K=P.subgraph(J).copy()
    ports=[{x for y in Q for x in P[y] if x in J} for Q in pockets]
    stats["max_port"]=max([stats["max_port"]]+list(map(len,ports)))
    for B in ports:K.add_edges_from(combinations(sorted(B),2))
    compat=oracle(H,stats)
    if any(len(B)>5 for B in ports):return False
    if len(J)>12 and sum(H.degree(v)<=4 for v in H)<2:return False
    freegraph=P.copy()
    freegraph.remove_edges_from(allowed)
    def full(V):
        return len(V)%2==0 and 2*len(mm(freegraph.subgraph(V)))==len(V)
    border=sorted({(x,y) for x in U for y in freegraph[x] if y in outside})
    stats["pockets"]+=len(pockets)
    for b in range(3):
        if b>len(outside):continue
        for links in combinations(border,b):
            if len(nodes(links))!=2*b:continue
            marks=nodes(links)
            for ext in combinations((outside&real)-marks,b):
                if not full(outside-marks-set(ext)):continue
                for inner in combinations((U&real)-marks,2-b):
                    holes=(marks&U)|set(inner)
                    opts=[]
                    for Q,B in zip(pockets,ports):
                        L=[]
                        for size in range(len(Q&holes)%2,len(B)+1,2):
                            for use in combinations(sorted(B),size):
                                edges=sorted((x,y) for x in use for y in freegraph[x] if y in Q-holes)
                                if any(len(nodes(Z))==2*size and full(Q-holes-nodes(Z))
                                       for Z in combinations(edges,size)):
                                    L.append(frozenset(use))
                        opts.append(L)
                    special=[i for i,Q in enumerate(pockets) if Q&holes]
                    base={edge(x,y):0 for x,y in P.subgraph(J).edges}
                    need=0
                    impossible=False
                    requests=[]
                    for i,L in enumerate(opts):
                        if i in special:continue
                        if not L:impossible=True
                        if frozenset() not in L:
                            requests.append(ports[i])
                            need+=1
                        for use in L:
                            if len(use)==2:base[tuple(sorted(use))]=int(frozenset() not in L) or base.get(tuple(sorted(use)),0)
                    # Only one obligatory pocket is possible in each deletion class.
                    for a,bp in combinations(requests,2):
                        x,y=min(a),min(bp)
                        if x==y or 2*len(mm(without(K,[x,y])))<len(J)-2:impossible=True
                    if impossible:continue
                    for pattern in product(*(opts[i] for i in special)):
                        removed=(holes&J).union(*pattern)
                        if len(removed)!=len(holes&J)+sum(map(len,pattern)):continue
                        # The chosen contacts are fixed. Pair any extra two within their own pocket.
                        for hu,hv in combinations(sorted(removed),2):
                            if any(len(use-{hu,hv})!=2 and len(use-{hu,hv})!=0 for use in pattern):continue
                            if not (holes&J)<={hu,hv}:continue
                            forced={tuple(sorted(use-{hu,hv})) for use in pattern if len(use-{hu,hv})==2}
                            if any(set(e)&a for e in forced for a in requests):
                                # Each required pair shares its deletion class with this forced pair.
                                continue
                            choice={e:w for e,w in base.items() if not set(e)&(removed-{hu,hv})}
                            choice.update({e:0 for e in forced})
                            if len(J)>12 and max(H.degree(hu),H.degree(hv))>4:continue
                            if chain(K,H,compat,hu,hv,choice,need,stats):return True
    return False

def poly(g,stats=None):
    if stats is None:stats=Counter()
    g=cap_twins(g,1)
    n=len(mm(g))
    if not n:return False
    if len(g)-2*n>96:return False
    A={edge(x,y) for x,y in g.edges if len(mm(without(g,[x,y])))==n-1}
    if n<=2:return True
    H=g.copy()
    H.remove_edges_from(A)
    if len(mm(H))>=n-1:return True
    if any(len(mm(without(H,e)))>=n-2 for e in A):return True
    D,B,C=ge(g,n)
    if D and max(map(len,D))<=23 and len(B)<=len(g)-2*n+5:
        stats["defpart"]+=1
        if small_allowed(g,n,A,[e for e in A if set(e).isdisjoint(C)]):return True
    if not C:return False
    real=set(g)
    P=g.copy()
    for x in range(max(g)+1,max(g)+1+len(g)-2*n):
        P.add_edges_from((x,y) for y in real)
    L=nx.Graph()
    L.add_nodes_from(C)
    L.add_edges_from(e for e in A if set(e)<=C)
    for J in nx.connected_components(L):
        if len(J)>=4 and component_case(P,real,J,A,n,stats):return True
    return False



def beta2(g,stats=None):
    n=len(mm(g))
    if n<2: raise ValueError("radius nu-2 is negative")
    if n==2:return 0
    return n-int(poly(g,stats))

def decide(g,b,stats=None):
    return beta2(g,stats)<=b
