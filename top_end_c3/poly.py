"""Fixed-c decision algorithm. No SAT or PM listing in the solver.
Graph labels may be arbitrary. All the internal routines use nonnegative integers.
"""
from common import nx, edge, mm, nodes, without, maximum_score
from collections import Counter, defaultdict
import sys
from itertools import combinations, product
from structure import cap_twins, ge

def pairs(g):
    return {edge(a,b) for a,b in g.edges}

def graph(V,E):
    L=nx.Graph()
    L.add_nodes_from(sorted(V))
    L.add_edges_from(sorted(E))
    return L

def pm(g):
    return len(g)%2==0 and 2*len(mm(g))==len(g)

def freepm(V,E):
    return pm(graph(V,(e for e in E if e[0] in V and e[1] in V)))

def choices(g,V,k):
    """All size k matchings, used only on the small-n kernel."""
    if k==0:
        yield frozenset()
        return
    if len(V)<2*k:return
    x=min(V)
    yield from choices(g,V-{x},k)
    for y in sorted(set(g[x])&V):
        for R in choices(g,V-{x,y},k-1):
            yield R|{edge(x,y)}

def small(g,n,c):
    if n==c:return 0
    # Direct bounded-depth alternating path test. Kernel order depends only on c.
    def ok(W):
        mate={x:y for a,b in W for x,y in [(a,b),(b,a)]}
        def aug(x,used,left):
            for y in set(g[x])-used:
                if y not in mate:return True
                z=mate[y]
                if left>1 and z not in used and aug(z,used|{y,z},left-1):return True
            return False
        return not any(aug(x,{x},n-c) for x in set(g)-set(mate))
    for k in range(n-n//(n-c+1),n):
        if any(ok(W) for W in choices(g,set(g),k)):return k
    return n

class Limit(Exception):
    pass

def fast(g,n,h,budget,stats):
    """Optional polynomial work-limited search. None means run the decomposition."""
    E=sorted(pairs(g))
    V=set(g)
    d=len(V)-2*n+2
    banned=defaultdict(list)
    tested={}
    cliques=all(g.subgraph(C).number_of_edges()==len(C)*(len(C)-1)//2 for C in nx.connected_components(g))
    if cliques:return n-1<=h
    def legal(W,e):
        if any(S<=W for S in banned[e]):return False
        if len(W)<h:return True
        key=W|{e}
        if key in tested:return tested[key]
        F=mm(g,lambda a:int(a in key))
        bad=F&key
        if len(bad)>h:
            R=frozenset([e]+sorted(bad-{e})[:h])
            assert R<=bad
            for a in R:banned[a].append(R-{a})
            tested[key]=False
        else:tested[key]=True
        return tested[key]
    def visit(rem,W,skip):
        nonlocal budget
        budget-=1
        if budget<0:raise Limit
        if len(W)==n-1:return True
        adj={x:[] for x in rem}
        for a,b in E:
            if a in rem and b in rem and not any(S<=W for S in banned[a,b]):
                adj[a].append(b)
                adj[b].append(a)
        if sum(not adj[x] for x in rem)>skip:return False
        x=min(rem,key=lambda v:(len(adj[v]),v))
        for y in sorted(adj[x],key=lambda v:(len(adj[v]),v)):
            e=edge(x,y)
            if legal(W,e) and visit(rem-{x,y},W|{e},skip):return True
        return skip>0 and visit(rem-{x},W,skip-1)
    try:return visit(V,frozenset(),d)
    except Limit:return None
    finally:stats['fast_nodes']+=len(tested)

def limits(h):
    B=(3*h+2)*(2*h+2)
    L=20*(B+2)*(h+1)
    return L,L*L+2*(2*h+2)**2

def signatures(H,S):
    """List exactly the attainable crossing sets with polynomial matching tests per prefix."""
    V=set(H)
    cut=sorted(e for e in pairs(H) if len(set(e)&S)==1)
    def go(i,U,F):
        while i<len(cut) and not U.isdisjoint(cut[i]):i+=1
        if i==len(cut):
            yield F
            return
        e=cut[i]
        for take in [True,False]:
            Q=U|set(e) if take else U
            J=without(H,Q)
            J.remove_edges_from(cut[:i+1])
            if pm(J):yield from go(i+1,Q,F|{e} if take else F)
    return list(go(0,set(),frozenset()))

def chain(H,select,holes,h,rewards,target,stats,width=None,step=None):
    """A representative with maximum reward per exact vector of conditional scores.
    Optional smaller bounds only used in instrumented tests on known decompositions.
    """
    L,D=limits(h)
    if step is not None:L=step
    if width is not None:D=width
    u,v=sorted(holes)
    V=frozenset(H)
    Hedges=pairs(H)
    adj=graph(V,select)
    stats['chains']+=1
    # Generate nested extensions directly. Memoize the maximum reward by state.
    seen={}
    cuts={}
    def profile(S,W):
        if S not in cuts:cuts[S]=signatures(H,S)
        C=cuts[S]
        stats['cross_sets']+=len(C)
        stats['multi']+=sum(len(F)>1 for F in C)
        result=[]
        for F in C:
            J=H.subgraph(S-nodes(F))
            result.append(maximum_score(J,W))
        return tuple(result)
    def fill(V0,W):
        if not V0:
            yield W
            return
        x=min(V0,key=lambda i:(len(set(adj[i])&V0),i))
        for y in sorted(set(adj[x])&V0):
            R=W|{edge(x,y)}
            if len(R)<=h or maximum_score(H,R)<=h:
                yield from fill(V0-{x,y},R)
    def visit(S,W):
        if S==V:return len(W&rewards)>=target
        if S:
            key=(S,profile(S,W))
            if key in seen and seen[key]>=len(W&rewards):return False
            seen[key]=len(W&rewards)
            stats['states']+=1
        R=V-S
        if len(R)<=L:
            # A direct last step is exhaustive, so no smaller final steps are necessary.
            return any(len(Z&rewards)>=target for Z in fill(R-holes,W))
        sizes=list(range(2 if S else 3,L+1,2))
        if not S and 5 in sizes:
            sizes.remove(5)
            sizes.insert(0,5)
        for k in sizes:
            for t in combinations(sorted(R-({v} if S else {u,v})),k-int(not S)):
                T=S.union(t) if S else frozenset(t)|{u}
                if sum(len(set(e)&T)==1 for e in Hedges)>D:continue
                for Z in fill(T-S-holes,W):
                    if visit(T,Z):return True
        return False
    return visit(frozenset(),frozenset())

def localize(P,J):
    r=max(P)+1
    R=without(P,J)
    R.add_node(r)
    R.add_edges_from((r,y) for x in J for y in P[x] if y not in J)
    parts,_,_=ge(R)
    pocket=next(A for A in parts if r in A)-{r}
    U=J|pocket
    pockets=list(map(frozenset,nx.connected_components(P.subgraph(pocket))))
    ports=[frozenset(x for x in J if not set(P[x]).isdisjoint(Q)) for Q in pockets]
    return U,pockets,ports

def pick(E,k):
    for T in combinations(sorted(E),k):
        if len(nodes(T))==2*k:yield frozenset(T)

def crosses(E,U):
    return {e for e in E if len(set(e)&U)==1}

def combine(P,allowed,free,big,caps,forced,holes,stats,cache):
    """Combine several active real components. Small-component paid edges are forced."""
    V=set(P)
    active=set().union(*big)
    loc={}
    for J in big:
        if J not in cache:cache[J]=localize(P,J)
        U,Q,T=cache[J]
        if any(len(t)>3*caps[J]+2 for t in T):return False
        loc[J]=U,Q,T
    FE={e for e in free if (holes|nodes(forced)).isdisjoint(e)}
    seams={}
    def choose_boundaries(i,fixed):
        if i<len(big):
            J=big[i]
            U=loc[J][0]
            need=len(holes-U)
            pool=crosses(FE,U)
            pool={e for e in pool if all(len(set(e)&S)!=1 or e in B for S,B in seams.values())}
            old=crosses(fixed,U)
            if len(old)>need:return False
            for B in pick([e for e in pool if nodes(fixed).isdisjoint(e)],need-len(old)):
                seams[J]=U,B|old
                if choose_boundaries(i+1,fixed|B):return True
                del seams[J]
            return False
        return plan(fixed)

    def plan(base):
        special=[]
        for J in big:
            U,Q,T=loc[J]
            lost=(holes|nodes(seams[J][1]))&U
            assert len(lost)==2
            for i,q in enumerate(Q):
                # Capture contacts fixed by another component's boundary as well.
                if q&(lost|active|nodes(base)):
                    special.append((J,i,len(lost&q)))
        pool={e for e in FE if all(len(set(e)&S)!=1 or e in B for S,B in seams.values())}
        fixedSets={}
        def assign(j,fixed):
            if j==len(special):return finish(pool,fixed,fixedSets)
            J,i,loss=special[j]
            q=loc[J][1][i]
            cand={e for e in pool if not set(e).isdisjoint(J) and not set(e).isdisjoint(q)}
            cand={e for e in cand if all(e not in E or e in taken for E,taken in fixedSets.values())}
            old=cand&fixed
            for k in (loss,loss+2):
                if k<len(old):continue
                for B in pick([e for e in cand if nodes(fixed).isdisjoint(e)],k-len(old)):
                    fixedSets[J,i]=cand,old|B
                    if assign(j+1,fixed|B):return True
                    del fixedSets[J,i]
            return False
        return assign(0,base)

    def finish(pool,fixed,patterns):
        stats['plans']+=1
        blocked=nodes(fixed|forced)|holes
        ext=V-blocked-active
        residual={e for e in pool if blocked.isdisjoint(e)}
        for E,_ in patterns.values():residual-=E
        # Remaining exterior pieces are assigned only when they can reach a core.
        groups=defaultdict(set)
        for C in nx.connected_components(graph(ext,(e for e in residual if set(e)<=ext))):
            boundary=crosses(residual,C)
            owners=[J for J in big if J&nodes(boundary)]
            if not owners:
                if not freepm(C,residual):return False
                continue
            if len(owners)!=1:return False
            J=owners[0]
            index=next((i for i,q in enumerate(loc[J][1]) if C<=q),None)
            if index is None or (J,index) in patterns:return False
            groups[J,index].update(C)
        for J in big:
            U,Q,T=loc[J]
            H=graph(J,[e for e in allowed if set(e)<=J])
            K=graph(J,pairs(P.subgraph(J))|{e for t in T for e in combinations(sorted(t),2)})
            h=caps[J]
            # Filter the entire port class, even if the pocket has no contacts.
            reps=[]
            sel=pairs(P.subgraph(J))
            rewards=set()
            for (owner,i),C in groups.items():
                if owner!=J:continue
                opts=set()
                for x,y in combinations(sorted(T[i]-blocked),2):
                    if any(a!=b and freepm(C-{a,b},residual)
                           for a in C if edge(a,x) in residual
                           for b in C if edge(b,y) in residual):
                        opts.add((x,y))
                sel.update(opts)
                if not freepm(C,residual):
                    if not opts:return False
                    x=min(T[i])
                    if any(x==r or not pm(without(K,[r,x])) for r in reps):return False
                    reps.append(x)
                    rewards.update(opts)
            # Direct holes, external contacts and special contacts exhaust blocked vertices on J.
            direct=(holes|nodes(seams[J][1]))&J
            options=[]
            covered=set(direct)
            for (owner,i),(_,B) in patterns.items():
                if owner!=J:continue
                t=nodes(B)&J
                covered.update(t)
                loss=len((holes|nodes(seams[J][1]))&Q[i])
                options.append([(set(A),t-set(A)) for A in combinations(sorted(t),loss)])
            if covered!=blocked&J:return False
            sel={e for e in sel if blocked.isdisjoint(e)}
            def solve_one(choice):
                ports=set(direct)
                s=set(sel)
                for A,R in choice:
                    ports.update(A)
                    if R:s.add(tuple(sorted(R)))
                if len(ports)!=2 or any(H.degree(x)>2*(h+1) for x in ports):return False
                return chain(H,s,ports,h,rewards,len(reps),stats)
            if not any(solve_one(Z) for Z in product(*options)):return False
        return True
    return choose_boundaries(0,frozenset())

def decomposition(g,n,h,stats):
    V=set(g)
    E=pairs(g)
    allowed={e for e in E if len(mm(without(g,e)))==n-1}
    forb=E-allowed
    d=len(g)-2*n
    P=g.copy()
    dummy=set(range(max(V)+1,max(V)+1+d))
    P.add_edges_from(product(sorted(dummy),sorted(V)))
    free=pairs(P)-allowed
    # The deficient component has bounded real order in a positive instance.
    parts,B,C=ge(g,n)
    if d:
        if len(B)>d+3*h+2 or any(len(A)>30*h+3 for A in parts):return False
    components=[frozenset(A) for A in nx.connected_components(graph(C,(e for e in allowed if set(e)<=C)))]
    cache={}
    for count in range(min(h,len(components))+1):
        for big in combinations(components,count):
            skip=set().union(*big)
            rest={e for e in allowed if skip.isdisjoint(e)}
            # Small components use <= h paid edges each, except the bounded deficient region.
            bound=h*h+(len(V-C)//2 if d else 0)
            for k in range(min(n-1,bound,len(rest))+1):
                for paid in pick(rest,k):
                    score=maximum_score(g,paid)
                    if score+count>h:continue
                    if not count:
                        if len(mm(without(graph(V,forb),nodes(paid))))>=n-1-k:return True
                        continue
                    for values in product(range(1,h-score+1),repeat=count):
                        if sum(values)>h-score:continue
                        caps=dict(zip(big,values))
                        for uv in combinations(sorted(V-nodes(paid)),2):
                            if combine(P,allowed,free,big,caps,paid,set(uv),stats,cache):return True
    return False

def drop(g,c=3,stats=None,shortcut=True):
    sys.setrecursionlimit(max(sys.getrecursionlimit(),1000+10*(len(g)+len(g.edges))))
    if stats is None:stats=Counter()
    g=nx.convert_node_labels_to_integers(g)
    n=len(mm(g))
    if not 1<=c<=n:raise ValueError('require 1 <= c <= matching number')
    if c==n:return True
    h=c-1
    g=cap_twins(g,h)
    if len(g)-2*n>(2*h+4)*2**(2*h+2):return False
    if shortcut:
        quick=fast(g,n,h,5000+50*len(g),stats)
        if quick is not None:
            stats['quick']+=1
            return quick
    stats['decomposition']+=1
    return decomposition(g,n,h,stats)

def beta(g,c=3,stats=None,shortcut=True):
    sys.setrecursionlimit(max(sys.getrecursionlimit(),1000+10*(len(g)+len(g.edges))))
    g=nx.convert_node_labels_to_integers(g)
    n=len(mm(g))
    if not 1<=c<=n:raise ValueError('require 1 <= c <= matching number')
    if n<2*c-1:return small(cap_twins(g,n),n,c)
    return n-int(drop(g,c,stats,shortcut))

def decide(g,b,c=3):
    return beta(g,c)<=b
