"""Independent exhaustive path, two CNFs and the c=2 solvers."""
from sat import (cases, maximums, check, Cadical195, Glucose4, nx, mm,
                 edge, maximum_score, nodes, Counter, Path, ast)
from verify import matchings, cost
from two import two
from two_fixed import two_fixed
from poly import poly, beta2
import sys

def bricks():
    for line in Path('brick.log').read_text().splitlines():
        if 'FOUND' in line:
            n,h=map(int,line.split()[:2])
            yield "brick",f"{n}_{h}",nx.Graph(ast.literal_eval(line[line.index('['):]))

def port(k):
    assert k>=4
    # high rows = 3, high columns = k-2. Remove low-row/low-column edges.
    g=nx.complete_bipartite_graph(k,k)
    g.remove_edges_from((x,y) for x in range(3,k) for y in range(2*k-2,2*k))
    g.add_edge(2*k,2*k+1)
    g.add_edges_from((x,y) for x in range(k) for y in (2*k,2*k+1))
    return g

def exhaust(g):
    M=list(matchings(g,set(g)))
    n=max(map(len,M))
    cand=[cost(g,m) for m in M if len(m)==n-1]
    ans=any(d>=n-1 for d in cand)
    beta=min((len(m) for m in M if cost(g,m)>n-2),default=n) if n>=2 else None
    return ans,beta

def double(g):
    F=list(maximums(g,set(g),len(mm(g))))
    a,b=[check(g,F,2,s) for s in (Cadical195,Glucose4)]
    assert a==b
    return a

def run(kind):
    assert __debug__ and kind in ['poly','two']
    solve=poly if kind=='poly' else two_fixed
    counts=Counter()
    stats=Counter()
    for i,g in enumerate(nx.graph_atlas_g()):
        ans,beta=exhaust(g)
        if kind=='two':assert two(g)==ans,('legacy',i)
        assert solve(g,stats)==ans,(kind,i)
        if kind=='poly' and beta!=None:assert beta2(g)==beta
        counts['atlas']+=1
        counts['atlasYES']+=ans
    print('atlas OK',dict(counts))
    misses=[]
    for k,l,g in list(cases())+list(bricks())+[('ports',str(b),port(b)) for b in (4,5,6)]:
        x=double(g)
        if k in ['target','seed'] and len(g)<=10:
            answer,beta=exhaust(g)
            assert answer==x
            if kind=='poly' and beta!=None:assert beta2(g)==beta
            counts['extra']+=1
        if kind=='two' and two(g)!=x:misses.append((k,l))
        ans=solve(g,stats)
        assert ans==x,(kind,k,l,sorted(g.edges),ans,x)
        counts[k]+=1
        counts['satYES']+=ans
        print(k,l,len(g),int(ans))
    if kind=='two':
        print('original discrepancies',misses)
        assert set(misses)=={('ports','4'),('ports','5'),('probe','46'),('probe','47'),('probe','48')}
    print("checked",dict(sorted(counts.items())))
    print("stats",dict(sorted(stats.items())))
    assert counts['atlas']==1253 and counts['extra']==50 and counts['brick']==4
    print("PASS")

if __name__=='__main__':
    kind=sys.argv[1]
    with open(kind+'.log','w',buffering=1) as f:
        sys.stdout=f
        run(kind)
        sys.stdout=sys.__stdout__
