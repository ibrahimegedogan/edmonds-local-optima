"""Exact repair costs by transfer across the strong components of a fixed PM."""
from collections import Counter
from itertools import product, permutations
from random import Random
from common import check_matching, nx, Model
from audit_sparse import facts

def exact(V,E):
    costs={}
    for x in V:
        rows=[u for u in V if u!=x]
        for cols in permutations(V,len(rows)):
            pairs=list(zip(rows,cols))
            if all(e in E for e in pairs):
                u,v,k=check_matching(V,V,E,pairs)
                costs[u,v]=max(costs.get((u,v),0),k)
    return costs


def transfer(V,E,stats):
    D=nx.DiGraph()
    D.add_nodes_from(V)
    D.add_edges_from(E)
    parts=nx.condensation(D)
    comp=parts.graph['mapping']
    nodes={i:sorted(parts.nodes[i]['members']) for i in parts}
    hist={i:exact(vs,{(a,b) for a,b in E if a in vs and b in vs}) for i,vs in nodes.items()}
    out={i:[] for i in parts}
    for u,v in E:
        if comp[u]!=comp[v]:
            out[comp[u]].append((u,v))
    if len(parts)>1:
        stats['reducible']+=1
    stats['longest DAG path'] = max(stats['longest DAG path'],nx.dag_longest_path_length(parts))
    costs={}
    for y in V:
        arrivals={y:0}
        for c in nx.topological_sort(parts):
            vs=nodes[c]
            for x in vs:
                optimum=max((arrivals[j]+hist[c][x,j] for j in vs if j in arrivals),default=0)
                if optimum:
                    costs[x,y]=optimum
            for u,v in out[c]:
                if (u,y) in costs:
                    arrivals[v]=max(arrivals.get(v,-1),costs[u,y])
    return costs


def main():
    stats=Counter()
    rng=Random(51341)
    for n in range(1,8):
        V=list(range(n))
        off=[(i,j) for i,j in product(V,V) if i!=j]
        for t in range((1<<len(off)) if n<=4 else 140):
            if n<=4:
                E={e for i,e in enumerate(off) if t>>i&1}
            else:
                E={(u,v) for u,v in off if rng.random()<(0.32 if u<v else (0.21 if t%2 else 0))}
            E.update((i,i) for i in V)
            a=exact(V,E)
            b=transfer(V,E,stats)
            assert a==b,(V,E,a,b)
            stats['graphs']+=1
            stats['attainable pairs']+=len(a)
            stats['unattainable pairs']+=n*n-len(a)
    print('exhaustive through side 4 with identity PM plus 420 seeded samples',dict(stats))
    # A tree, two directed 3-cycles with a crossing, and a dense one-way
    # two-level DAG. None of the conclusions depend on the choice of PM.
    for n,F in [(5,[(i,i+1) for i in range(4)]),
                (6,[(0,1),(1,2),(2,0),(2,3),(3,4),(4,5),(5,3)]),
                (7,[(i,j) for i in range(3) for j in range(3,7)])]:
        V=list(range(n))
        E={e:True for e in F+[(i,i) for i in V]}
        result=max(transfer(V,E,Counter()).values())
        print('facts',facts(V,V,E),'R',result)
        for k in (3,4):
            m=Model()
            m.witness(V,V,E,k)
            m.solve(str(k),result>k)
    print('PASS')


if __name__=='__main__':
    main()
