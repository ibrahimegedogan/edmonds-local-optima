"""Exact structural algorithm. The factor-critical subroutine uses enumeration.
Input graphs here and in the tests have nonnegative integer labels."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'frontiers'/'.deps'))
from itertools import product
from collections import defaultdict,Counter
from functools import lru_cache
import networkx as nx

def edge(u,v):
    return (min(u,v),max(u,v))

def mm(g,weight=None):
    if weight is None:
        ans=nx.max_weight_matching(g,maxcardinality=True)
    else:
        q=nx.Graph()
        q.add_nodes_from(g)
        q.add_weighted_edges_from((u,v,weight(edge(u,v))) for u,v in g.edges)
        ans=nx.max_weight_matching(q,maxcardinality=True)
    return frozenset(edge(a,b) for a,b in ans)

def nodes(m):
    return {x for e in m for x in e}

def without(g,V):
    return g.subgraph(set(g)-set(V)).copy()

def maximum_score(g,m):
    return len(mm(g,lambda e:int(e in m)) & m)

def cap_twins(g,h):
    groups=defaultdict(list)
    for x in g:
        if g.degree(x)<=2*h+2:
            groups[frozenset(g[x])].append(x)
    remove={x for N,vs in groups.items() for x in sorted(vs)[len(N)+2:]}
    return without(g,remove)

def ge(g,n=None):
    if n is None: n=len(mm(g))
    D={x for x in g if len(mm(without(g,[x])))==n}
    A=set().union(*(set(g[x]) for x in D))-D
    C=set(g)-D-A
    parts=sorted(map(frozenset,nx.connected_components(g.subgraph(D))),key=min)
    assert len(parts)-len(A)==len(g)-2*n
    return parts,A,C

def perfect(g,vertices):
    if not vertices:
        yield frozenset()
        return
    x=min(vertices,key=lambda v:(len(set(g[v])&vertices),v))
    for y in sorted(set(g[x])&vertices):
        for rest in perfect(g,vertices-{x,y}):
            yield rest|{edge(x,y)}

def sat_exits(g,part,T,z,real,h):
    from pysat.solvers import Cadical195
    from pysat.card import CardEnc
    from pysat.formula import IDPool
    P=IDPool()
    H=without(g,set(g)-part|{z})
    edges=sorted(edge(a,b) for a,b in H.edges)
    ids={e:P.id(e) for e in edges}
    clauses=[]
    for x in H:
        lits=[ids[edge(x,y)] for y in H[x]]
        if not lits: return {}
        clauses.extend(CardEnc.equals(lits,bound=1,vpool=P).clauses)
    out={}
    graphs=[g.subgraph(part-{t}).copy() for t in T]
    for caps in product(range(h+1),repeat=len(T)):
        if any(all(x<=y for x,y in zip(p,caps)) for p in out): continue
        with Cadical195(bootstrap_with=clauses) as solver:
            while solver.solve():
                model=set(solver.get_model())
                W=frozenset(e for e in edges if ids[e] in model)
                paid=frozenset(e for e in W if set(e)<=real)
                for K,b in zip(graphs,caps):
                    F=mm(K,lambda e:int(e in paid))
                    if len(F&paid)>b:
                        lits=[ids[e] for e in F if e in ids and set(e)<=real]
                        solver.append_formula(CardEnc.atmost(lits,bound=b,vpool=P).clauses)
                        break
                else:
                    out[caps]=W
                    break
    return out

def exits(g,part,T,z,real,h):
    """Local oracle. Compute all nondominated terminal vectors for fixed z."""
    if len(part)>=15 and (h+1)**len(T)<=150:
        return sat_exits(g,part,T,z,real,h)
    profiles={}
    # Bit-mask weighted matching DP is used only inside this exponential oracle.
    V=sorted(part)
    pos={v:i for i,v in enumerate(V)}
    N=[sum(1<<pos[y] for y in g[x] if y in part) for x in V]
    allmask=(1<<len(V))-1
    def profile(W):
        partner=[0]*len(V)
        for a,b in W:
            partner[pos[a]]=1<<pos[b]
            partner[pos[b]]=1<<pos[a]
        @lru_cache(None)
        def best(mask):
            if not mask: return 0
            i=min((j for j in range(len(V)) if mask>>j&1),
                  key=lambda j:(N[j]&mask).bit_count())
            opt=N[i]&mask
            rem=mask^(1<<i)
            ans=-len(V)-1
            while opt:
                b=opt&-opt
                opt-=b
                ans=max(ans,int(partner[i]==b)+best(rem^b))
                if ans>h: break
            return ans
        result=tuple(best(allmask^(1<<pos[t])) for t in T)
        best.cache_clear()
        assert min(result)>=0
        return result
    for R in perfect(g,part-{z}):
        w=frozenset(e for e in R if e[0] in real and e[1] in real)
        p=profile(w)
        if max(p)>h: continue
        profiles[p]=R
        if not any(p): break
    return {p:r for p,r in profiles.items()
            if not any(q!=p and all(a<=b for a,b in zip(q,p)) for q in profiles)}

def root(g,u,real,h,H,stats):
    """g has a PM. The witness must expose u, and all non-real vertices must be covered."""
    k=len(g)//2
    nbor=[y for y in g[u] if len(mm(without(g,[u,y])))==k-1]
    if len(nbor)>2*(H+1):
        stats["degree"]+=1
        return None
    parts,A,C=ge(without(g,[u]),k-1)
    if len(C)>2*H:
        stats["even"]+=1
        return None
    CW=mm(g.subgraph(C),lambda e:-int(set(e)<=real))
    base=sum(set(e)<=real for e in CW)
    if base>h: return None
    rows=sorted(A|{u})
    blocks=list(range(len(parts)))
    # Negative labels for columns.
    B=nx.Graph()
    B.add_nodes_from(rows+[-j-1 for j in blocks])
    endpoints={}
    for j in blocks:
        for a in rows:
            Y=sorted(set(g[a])&parts[j])
            if Y:
                endpoints[a,j]=Y
                B.add_edge(a,-j-1)
    F=mm(B)
    assert len(F)==len(parts)
    allowed={j:[a for a in rows if (a,j) in endpoints and
             (edge(a,-j-1) in F or len(mm(without(B,[a,-j-1])))==len(parts)-1)] for j in blocks}
    flex=[j for j in blocks if len(allowed[j])>1]
    if len(flex)>3*H+2:
        stats["flex"]+=1
        return None
    rig=set(blocks)-set(flex)
    T={j:sorted({y for a in allowed[j] for y in endpoints[a,j]}) for j in blocks}
    if any(len(t)>2*(H+1) for t in T.values()):
        stats["terminals"]+=1
        return None
    stats["expanded"]+=1
    stats["largest"]=max(stats["largest"],max(map(len,parts)))
    # Choice of row u in the second assignment denotes the uncovered column.
    options=defaultdict(dict)
    for j,D in enumerate(parts):
        for z in sorted(D):
            R=exits(g,D,T[j],z,real,h)
            for a in rows:
                if a==u:
                    if z not in real: continue
                    link=frozenset()
                elif z in endpoints.get((a,j),()):
                    link=frozenset([edge(a,z)])
                else: continue
                for p,W in R.items():
                    vec=tuple(max(p[i]+int(a==r and a!=u and y==z and {a,z}<=real)
                              for i,y in enumerate(T[j]) if y in endpoints[r,j]) for r in allowed[j])
                    if max(vec)<=h-base:
                        options[a,j][vec]=W|link
        if not any(options[a,j] for a in rows): return None
    palettes=[sorted({v for a in rows for v in options[a,j]}) for j in flex]
    for selection in product(*palettes):
        chosen=dict(zip(flex,selection))
        costs={edge(a,-j-1):v for j,t in chosen.items() for a,v in zip(allowed[j],t)}
        worst=base+sum(costs.get(e,0) for e in mm(B,lambda e:costs.get(e,0)))
        if worst>h: continue
        L=nx.Graph()
        L.add_nodes_from(B)
        partial={}
        for (a,j),vs in options.items():
            if not vs: continue
            v=min(vs) if j in rig else chosen[j]
            if v not in vs: continue
            L.add_edge(a,-j-1,weight=-v[0] if j in rig else 0)
            partial[edge(a,-j-1)]=vs[v]
        links=mm(L)
        if len(links)!=len(parts): continue
        worst-=sum(L[a][b]["weight"] for a,b in links)
        if worst>h: continue
        candidate=CW.union(*(partial[e] for e in links))
        assert len(candidate)==k-1 and u not in nodes(candidate)
        assert set(g)-real<=nodes(candidate)
        assert len(nodes(candidate))==2*len(candidate)
        return frozenset(e for e in candidate if set(e)<=real)
    return None

def structural(g,c,stats=None):
    """Return a strict-drop certificate or None. Also supports c=n (radius 0)."""
    if stats is None: stats=Counter()
    n=len(mm(g))
    if not n: return None
    h=c-1
    r=cap_twins(g,h)
    assert len(mm(r))==n
    real=set(r)
    d=len(r)-2*n
    if d>(2*h+4)*2**(2*h+2):
        stats["deficiency"]+=1
        return None
    for x in range(max(real)+1,max(real)+1+d):
        r.add_edges_from((x,y) for y in real)
    for u in sorted(real,key=lambda a:(r.degree(a),a)):
        M=root(r,u,real,h,h+d,stats)
        if M is not None:
            assert len(M)==n-1 and maximum_score(g,M)<=h
            return M
    return None
