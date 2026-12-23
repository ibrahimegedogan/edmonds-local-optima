"""Exact small-graph implementations of the algorithms in the report."""
from itertools import combinations, product
from functools import lru_cache
from common import nx, has_pm


def ball(G, roots, r):
    B = set(roots) if r>=0 else set()
    for _ in range(r):
        B.update({w for v in B for w in G[v]})
    return B


def short(G, F, mate, k, partial=False):
    # Never regard an unassigned vertex of the residual graph as free.
    def step(u, used, j):
        for v in G[u]:
            if v in used or mate.get(u)==v:
                continue
            if v in F:
                return True
            if j>1:
                if partial:
                    assert v in mate
                w=mate[v]
                if w not in used and step(w,used|{v,w},j-1):
                    return True
        return False
    return any(step(x,{x},k) for x in F)


def oracle(G, blossom=False):
    @lru_cache(None)
    def pm(W):
        if not W:
            return True
        if blossom:
            return has_pm(G.subgraph(W))
        u=min(W)
        return any(pm(W-{u,v}) for v in G[u] if v in W)
    return pm


def fixed(G, F, k, pm, left=None):
    F=frozenset(F)
    roots=F if left is None else F & left
    if any(u in F for x in F for u in G[x]):
        return False
    if len(F)==2:
        x,y=F
        if y not in ball(G,[x],2*k-1):
            return pm(frozenset(G)-F)
    W=ball(G,roots,2*k-3)-F
    if left is not None:
        W-=left
    mate={}
    def fill():
        if len(mate)>=len(W) and W<=mate.keys():
            return not short_from_roots() and pm(frozenset(set(G)-F-mate.keys()))
        u=min(W-mate.keys())
        for v in G[u]:
            if v in F or v in mate:
                continue
            mate[u],mate[v]=v,u
            ok=fill()
            del mate[u],mate[v]
            if ok:
                return True
        return False
    def short_from_roots():
        if left is None:
            return short(G,F,mate,k,True)
        S=set(roots)
        for j in range(k):
            T={v for u in S for v in G[u]}
            if T & F:
                return True
            if j+1<k:
                S.update(mate[v] for v in T)
        return False
    return fill()


def maximum(G):
    E=nx.max_weight_matching(G,maxcardinality=True)
    return {i:j for u,v in E for i,j in [(u,v),(v,u)]}


def cone_decide(G, left, P, k, method=None, stats=None):
    """Use forward closure from the index of each candidate free column."""
    assert len(P)==len(G)
    for j in sorted(left):
        rows={j}
        q=[j]
        for u in q:
            for v in G[u]:
                if P[v] not in rows:
                    rows.add(P[v])
                    q.append(P[v])
        y=P[j]
        W=rows|{P[i] for i in rows}
        H=G.subgraph(W)
        if not rows<=ball(G,[y],2*k-1):
            if stats is not None:
                stats['far']+=1
            return True
        if method is None:
            pm=oracle(H)
            yes=any(fixed(H,{x,y},k,pm,rows) for x in rows)
        else:
            yes=method(H,rows,y,k)
        if stats is not None:
            stats['cones']+=1
        if yes:
            return True
    return False


def all_matchings(G,W):
    if not W:
        yield frozenset()
        return
    u=min(W)
    yield from all_matchings(G,W-{u})
    for v in G[u]:
        if v in W:
            for A in all_matchings(G,W-{u,v}):
                yield A|{(u,v)}


def pack_decide(G,P,a,k,stats):
    """Finite implementation with exhaustive matching enumeration *inside*
    each bounded ball. Enumerates all supported changes, including disconnected
    ones. The greedy search stops if a separated family has been found.
    """
    if a>len(P)//2:
        return False
    D=2*k-1
    b=max((len(ball(G,[u],D)) for u in G),default=1)
    f=len(G)-len(P)+2*a
    h=2*a*(f*b+1)
    H=((len(G)-len(P))*b+1)*h
    limit=min(len(G),2*H*(f+f*b))
    P_edges=frozenset((u,v) for u,v in P.items() if u<v)

    def changes(W):
        W=frozenset(u for u in W if u not in P or P[u] in W)
        old=frozenset(e for e in P_edges if e[0] in W)
        for A in all_matchings(G,W):
            loss=len(old)-len(A)
            if loss<1:
                continue
            Z={v for e in old^A for v in e}
            if len(Z)>limit:
                continue
            mate={i:j for u,v in (P_edges-old)|A for i,j in [(u,v),(v,u)]}
            if not short(G,G.nodes-mate.keys(),mate,k):
                yield Z,loss

    blocked=set()
    full=set(G)
    count=0
    for u in G:
        if u in blocked:
            continue
        W=ball(G,[u],min(len(G),D*limit))-blocked
        # One pass is enough when enumerating *all* changes in a ball.
        for Z,loss in changes(W):
            if Z & blocked:
                continue
            blocked |= ball(G,Z,D)
            count+=loss
            if count>=a:
                stats['packed']+=1
                return True
        if W|blocked==full:
            break
    stats['residual']+=1
    region=ball(G,blocked,min(len(G),D*limit))
    return any(loss>=a for Z,loss in changes(region))


def label_dp(H,L,y,k):
    """Tree decomposition DP. Evaluate edges at the topmost containing bag.
    The free row is chosen inside the dynamic program.
    """
    _,tree=nx.approximation.treewidth_min_fill_in(H)
    root=next(iter(tree))
    def visit(B,parent):
        sep=B & parent if parent is not None else frozenset()
        children=[(B & C,visit(C,B)) for C in tree[B] if C!=parent]
        edges=[(u,v) for u in B & L for v in H[u] if v in B and not {u,v}<=sep]
        ans={}
        bag=sorted(B)
        for vals in product(*[range(k+1) if u in L else [k+1] if u==y else range(1,k+1) for u in bag]):
            t=dict(zip(bag,vals))
            if any(t[v]>t[u]+1 for u,v in edges):
                continue
            states={frozenset()}
            for I,T in children:
                opts=T.get(tuple(t[v] for v in sorted(I)),())
                states={s|z for s in states for z in opts if not s&z}
                if not states:
                    break
            for u,v in edges:
                if t[u]==t[v]:
                    states|={s|{u,v} for s in states if u not in s and v not in s}
            need={v for v in B-sep if v!=y and t[v]!=0}
            for s in states:
                if s-sep==need:
                    ans.setdefault(tuple(t[v] for v in sorted(sep)),set()).add(s&sep)
        return ans
    return bool(visit(root,None))
