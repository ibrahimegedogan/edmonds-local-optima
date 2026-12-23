# Preserved reference implementation with the five-port correction (see report).
"""Decision at c=2. Finite tests enumerate PMs for transparent cut tables.
The polynomial implementation in the report uses matching oracles instead."""
from structure import *
from sat import maximums
from itertools import combinations
from functools import lru_cache

def tight_shores(H,Fs,u,v):
    """Enumerate eligible shores by growing their connected u-side.
    Closing one crossed edge forces equality across every edge cooccurring with it."""
    V=frozenset(H)
    co=defaultdict(set)
    for F in Fs:
        for e in F:co[e].update(F-{e})
    def rec(S,T):
        while True:
            cut={edge(x,y) for x in S for y in H[x] if y in T}
            if len(cut)>16:return
            eq=set().union(*(co[e] for e in cut))
            if eq&cut:return
            a=S|{x for e in eq if S.intersection(e) for x in e}
            b=T|{x for e in eq if T.intersection(e) for x in e}
            if a&b:return
            if a==S and b==T:break
            S,T=a,b
        if len(S|T)==len(V):
            if len(S)%2 and 1<len(S)<len(V)-1 and all(len(F&cut)==1 for F in Fs):
                yield S
            return
        # connected graph ensures a yet unassigned endpoint exists
        x=next(x for y in sorted(S|T) for x in H[y] if x not in S|T)
        yield from rec(S|{x},T)
        yield from rec(S,T|{x})
    yield from rec(frozenset([u]),frozenset([v]))

def chain(K,H,Fs,u,v,choice,need,stats):
    """Each selectable edge has reward zero or one. Maximize total reward.
    The PM enumeration is used to tabulate all possible transitions, including skips."""
    V=frozenset(K)
    @lru_cache(None)
    def local(D):
        opts=[]
        for L in perfect(K,D-{u,v}):
            if not L<=choice.keys():continue
            scores=tuple(len(F&L) for F in Fs)
            if max(scores)>1:continue
            opts.append((scores,sum(choice[e] for e in L)))
        return opts
    if len(V)<=12:
        return any(w==need for _,w in local(V))
    shores=[frozenset()]+sorted(tight_shores(H,Fs,u,v),key=len)+[V]
    stats["cutlists"]+=1
    stats["cuts"]+=len(shores)-2
    dp={shores[0]:{(0,)*len(Fs):0}}
    for i,T in enumerate(shores[1:],1):
        label=[next((e for e in F if len(T.intersection(e))==1),None) for F in Fs]
        new={}
        for S in shores[:i]:
            if not S<T or len(T-S)>12 or not dp[S]:continue
            for p,w in local(T-S):
                for old,cost in dp[S].items():
                    q=tuple(a+b for a,b in zip(old,p))
                    if max(q)>1:continue
                    groups={label[j] for j,b in enumerate(q) if b}
                    state=tuple(int(x in groups) for x in label)
                    new[state]=max(new.get(state,-1),cost+w)
                    if T==V and w+cost==need:
                        stats["chainYES"]+=1
                        return True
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
    def search(V,E,t):
        if t+len(mm(H.subgraph(V)))>=bound:return True
        if t==bound or not E or t+len(V)//2<bound:return False
        for i,e in enumerate(E):
            if search(V-set(e),[f for f in E[i+1:] if not set(e)&set(f) and not ext(e,f)],t+1):return True
        return False
    return search(set(g),sorted(restricted),0)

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
    for B in ports:K.add_edges_from(combinations(sorted(B),2))
    Fs=list(perfect(H,frozenset(J)))
    assert Fs
    # Confirm the added cliques on all test instances.
    assert set(Fs)==set(perfect(K,frozenset(J)))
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
                            if chain(K,H,Fs,hu,hv,choice,need,stats):return True
    return False

def two_fixed(g,stats=None):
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
