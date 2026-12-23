"""All vertex labels are distinct integers. No alternating-walk oracle is used for decisions."""
from itertools import combinations
from collections import deque
import networkx as nx
import pysat
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def edge(u,v):
    return (u,v) if u < v else (v,u)


def pm(g, remove=()):
    h = g.subgraph(set(g)-set(remove)) if remove else g
    return len(h)%2 == 0 and 2*len(nx.max_weight_matching(h,maxcardinality=True)) == len(h)


def validate(g, planar=True):
    assert not g.is_directed() and not g.is_multigraph() and nx.number_of_selfloops(g)==0
    yes, cert = nx.check_planarity(g)
    if planar is not None:
        assert yes == planar
    if yes:
        cert.check_structure()
    assert pm(g)
    return yes


def matchings(g, vertices):
    if not vertices:
        yield ()
        return
    u = min(vertices, key=lambda v: (len(vertices.intersection(g[v])),v))
    for v in sorted(vertices.intersection(g[u])):
        for m in matchings(g, vertices-{u,v}):
            yield (edge(u,v),)+m


def mate(m):
    return {i:j for a,b in m for i,j in ((a,b),(b,a))}


def shortest(g,x,y,m,walk=False):
    """BFS over SIMPLE vertex sequences. The walk switch is solely a negative control."""
    p = mate(m)
    assert len(p)==2*len(m) and set(p)==set(g)-{x,y} and all(g.has_edge(*e) for e in m)
    q=deque([(x,)])
    seen={x}
    while q:
        s=q.popleft()
        a=s[-1]
        if y in g[a]:
            return s+(y,)
        for u in g[a]:
            if u not in p or p[u]==a:
                continue
            v=p[u]
            if walk:
                if v in seen:
                    continue
                seen.add(v)
            elif u in s or v in s:
                continue
            q.append(s+(u,v))
    raise AssertionError("no augmentation")


def ge(g,y):
    d={v for v in g if v!=y and pm(g,(v,y))}
    a={u for v in d for u in g[v]}-d-{y}
    return d,a,set(g)-d-a-{y}


def low(g,x,y,k):
    assert k in (1,2)
    if y in g[x]:
        return False
    h=g.subgraph(set(g)-{x,y}).copy()
    if k==2:
        h.remove_edges_from([(u,v) for u,v in h.edges if
            (u in g[x] and v in g[y]) or (v in g[x] and u in g[y])])
    return pm(h)


def rectangle(g,x,y,m):
    if y in g[x]:
        return False
    p=mate(m)
    return not any(p[b] in g[p[a]] for a in g[x] for b in g[y])


def odd_paths(g,k):
    """Enumerate simple odd paths, one orientation each, with arbitrary ends."""
    def dfs(path,used):
        u=path[-1]
        if len(path)%2==0 and u>path[0]:
            yield path
        if len(path)==2*k:
            return
        for v in g[u]:
            if v not in used:
                yield from dfs(path+(v,),used|{v})
    for x in g:
        yield from dfs((x,),{x})


def two_sat(g,ks,truth,pairs=(),fixed=()):
    """Boolean matching and endpoint flags. Both solvers start with unrestricted calls.
    truth[k] contains all unordered feasible YES pairs. fixed holds (x,y,M,cost)."""
    pool=IDPool()
    f={v:pool.id(('free',v)) for v in g}
    m={edge(*e):pool.id(edge(*e)) for e in g.edges}
    cnf=[]
    def eq(vs,n):
        cnf.extend(CardEnc.equals(vs,bound=n,vpool=pool,encoding=EncType.seqcounter).clauses)
    eq(list(f.values()),2)
    for u in g:
        eq([f[u]]+[m[edge(u,v)] for v in g[u]],1)
    limit={k:pool.id(('block',k)) for k in range(1,max(ks)+1)}
    count=0
    for p in odd_paths(g,max(ks)):
        count+=1
        cnf.append([-limit[len(p)//2],-f[p[0]],-f[p[-1]]]+
                   [-m[edge(p[i],p[i+1])] for i in range(1,len(p)-1,2)])
    calls=0
    for engine in ('cadical195','g4'):
        with Solver(name=engine,bootstrap_with=cnf) as solver:
            for k in ks:
                gates=[lit if j<=k else -lit for j,lit in limit.items()]
                tests=[([],bool(truth[k]))]
                tests.extend(([f[x],f[y]],edge(x,y) in truth[k]) for x,y in pairs)
                tests.extend(([f[x],f[y]]+[m[edge(*e)] for e in z],c>k) for x,y,z,c in fixed)
                for assumptions,answer in tests:
                    calls+=1
                    result=solver.solve(assumptions=gates+assumptions)
                    assert result==answer,(engine,k,list(g.edges),assumptions,result,answer)
                    if result:
                        model=set(solver.get_model())
                        x,y=[v for v in g if f[v] in model]
                        z=[e for e in m if m[e] in model]
                        assert len(shortest(g,x,y,z))//2>k
    return calls,count


def exact(g,ks):
    truth={k:set() for k in ks}
    for x,y in combinations(sorted(g),2):
        for m in matchings(g,set(g)-{x,y}):
            c=len(shortest(g,x,y,m))//2
            for k in ks:
                if c>k:
                    truth[k].add((x,y))
    return truth

