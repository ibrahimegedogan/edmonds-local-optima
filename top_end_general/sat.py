"""Unrestricted solver comparison. CNF variables include every edge and vertex."""
from structure import *
from examples import *
from verify import cost,isbrick
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195,Glucose4
from itertools import combinations
import pysat
import platform
import ast
from pathlib import Path

def maximums(g,V,n):
    if not n:
        yield frozenset()
        return
    if len(V)<2*n:return
    x=min(V,key=lambda u:(len(set(g[u])&V),u))
    if len(V)>2*n:yield from maximums(g,V-{x},n)
    for y in sorted(set(g[x])&V):
        for F in maximums(g,V-{x,y},n-1):
            yield F|{edge(x,y)}

def check(g,Fs,c,Engine):
    n=len(Fs[0])
    I=IDPool()
    E={edge(a,b):I.id(edge(a,b)) for a,b in g.edges}
    holes={a:I.id(a) for a in g}
    clauses=[]
    for x in g:
        v=[holes[x]]+[E[edge(x,y)] for y in g[x]]
        clauses.extend(CardEnc.equals(v,bound=1,vpool=I).clauses)
    clauses.extend(CardEnc.equals(list(holes.values()),bound=len(g)-2*n+2,vpool=I).clauses)
    # Full PM constraints. For h=1 directly emit co-extension conflicts.
    if c==2:
        clauses.extend([[-a,-b] for a,b in sorted({(E[e],E[f]) for F in Fs for e,f in combinations(sorted(F),2)})])
    else:
        for F in Fs:
            clauses.extend(CardEnc.atmost([E[e] for e in sorted(F)],bound=c-1,vpool=I).clauses)
    with Engine(bootstrap_with=clauses) as s:
        if not s.solve():return False
        model=set(s.get_model())
    M=frozenset(e for e,v in E.items() if v in model)
    assert len(M)==n-1 and len(nodes(M))==2*len(M)
    assert max(len(F&M) for F in Fs)<c and maximum_score(g,M)<c
    if len(g)<=14:assert cost(g,M)>n-c
    return True

def cases():
    for t in range(3,21): yield 'flex',str(t),flexible(t)
    for name,g in targeted():yield 'target',name,g
    for name,g in seeded():yield 'seed',name,g
    for i,line in enumerate(Path(__file__).with_name('probe.log').read_text().splitlines()):
        if line.startswith("example "):
            edges=ast.literal_eval(line[line.index("["):line.index(" other")])
            G=nx.Graph()
            G.add_edges_from(edges)
            yield 'probe',str(i),G

def mean_reject(g,Fs,c):
    k=len(Fs[0])-1
    count=Counter(e for F in Fs for e in F)
    q=g.copy()
    for x in range(max(g)+1,max(g)+1+len(g)-2*k):
        q.add_edges_from((x,y) for y in g)
    M=mm(q,lambda e:-count[e])
    assert 2*len(M)==len(q)
    return sum(count[e] for e in M)>(c-1)*len(Fs)

def run():
    assert __debug__
    print('versions',platform.python_version(),nx.__version__,pysat.__version__)
    stats=Counter()
    actual=Counter()
    for group,label,g in cases():
        n=len(mm(g))
        Fs=list(maximums(g,set(g),n))
        A=frozenset().union(*Fs)
        assert Fs and len(set(Fs))==len(Fs)
        if group=='flex':
            assert len(Fs)==int(label) and len(A)==g.number_of_edges()
            assert nx.check_planarity(g)[0] and not nx.is_bipartite(g)
        tests=range(1,min(3,n-1)+1)
        result=''
        for c in tests:
            x=check(g,Fs,c,Cadical195)
            y=check(g,Fs,c,Glucose4)
            if mean_reject(g,Fs,c):
                stats["mean"]+=1
                z=False
            else:
                z=structural(g,c,stats) is not None
            assert x==y==z,(label,c,x,y,z)
            result+=str(int(x))
            actual['checks']+=1
            actual['yes' if x else 'no']+=1
        if group=='flex':assert result=='011'
        if label.startswith("padded"):assert result=='001'
        flags=[]
        if 2*n==len(g) and len(A)==g.number_of_edges() and nx.is_connected(g):flags.append('covered')
        if group=='target' and len(g)<=20 and isbrick(g):flags.append('brick')
        if nx.check_planarity(g)[0]:flags.append('planar')
        if not nx.is_bipartite(g):flags.append('nonbip')
        if len(g)>2*n:flags.append("deficient")
        if all(d==3 for _,d in g.degree()):flags.append('cubic')
        actual.update(flags)
        actual[group]+=1
        actual['graphs']+=1
        print(group,label,len(g),g.number_of_edges(),n,len(Fs),result,','.join(flags),flush=True)
    print("per engine",dict(sorted(actual.items())))
    print("structure",dict(sorted(stats.items())))
    print("PASS")
if __name__=='__main__':run()
