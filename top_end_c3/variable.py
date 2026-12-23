"""Variable c, fixed radius 3. Full biclique reduction with both same-shore edges."""
from common import *
from random import Random

def instance(A,p,brick):
    t=len(A)+2
    q=p+2
    m=2*t+4
    n=m+1
    g=nx.Graph()
    g.add_nodes_from(range(2*n))
    g.add_edges_from((i,j+n) for i in range(m) for j in range(m)
                     if max(i,j)>=t or (max(i,j)<len(A) and not A[i][j]))
    g.add_edges_from((i,2*n-1) for i in range(t,t+q))
    g.add_edges_from((n-1,n+i) for i in range(t,t+q))
    if brick:
        g.add_edge(t,t+1)
        g.add_edge(t+n,t+n+1)
    return g

def check(g,engine):
    # Every edge and every hole. Forbid *simple* augmentations with 1,2 or 3 new edges.
    P=IDPool()
    E={edge(x,y):P.id(edge(x,y)) for x,y in g.edges}
    H={x:P.id(x) for x in g}
    with engine() as s:
        for x in g:
            s.append_formula(CardEnc.equals([H[x]]+[E[edge(x,y)] for y in g[x]],1,vpool=P).clauses)
        s.append_formula(CardEnc.equals(list(H.values()),2,vpool=P).clauses)
        # R(a,z) means a free and z matched to a neighbor of a. The count
        # strengthens propagation without choosing the holes or their colors.
        R={}
        for a in g:
            reach=[]
            for z in g:
                if z==a:continue
                lits=[E[edge(z,x)] for x in set(g[z])&set(g[a])]
                if not lits:continue
                q=P.id(('reach',a,z))
                R[a,z]=q
                reach.append(q)
                s.add_clause([-q,H[a]])
                s.add_clause([-q]+lits)
                for e in lits:s.add_clause([-H[a],-e,q])
            if len(reach)<g.degree(a):s.add_clause([-H[a]])
            else:
                for cl in CardEnc.atleast(reach,g.degree(a),vpool=P).clauses:
                    s.add_clause([-H[a]]+cl)
        for a,b in combinations(sorted(g),2):
            if g.has_edge(a,b):
                s.add_clause([-H[a],-H[b]])
                continue
            for u,v in [(a,b),(b,a)]:
                for z in g[v]:
                    if (u,z) in R:s.add_clause([-H[v],-R[u,z]])
            for z,w in g.edges:
                for u,v in [(a,b),(b,a)]:
                    if (u,z) in R and (v,w) in R:s.add_clause([-R[u,z],-R[v,w]])
        if not s.solve():return False
        pos=set(s.get_model())
        W={e for e,v in E.items() if v in pos}
        assert 2*len(W)==len(g)-2 and len(nodes(W))==2*len(W)
        assert len(g)//2-maximum_score(g,W)>3
        return True

def run():
    rng=Random(9341)
    for r in (1,2,3,4):
        inputs=[[[int((i*r+j) in ones) for j in range(r)] for i in range(r)]
                for ones in (set(),set(range(r*r)),{i*(r+1) for i in range(r)})]
        for _ in range(2):
            inputs.append([[rng.randrange(2) for j in range(r)] for i in range(r)])
        for A in inputs:
            for p in {1,r,(r+1)//2}:
                expected=any(all(A[i][j] for i in I for j in J)
                             for I in combinations(range(r),p) for J in combinations(range(r),p))
                for brick in [False,True]:
                    g=instance(A,p,brick)
                    assert 2*len(mm(g))==len(g) and nx.node_connectivity(g)>=3
                    assert nx.is_bipartite(g)!=brick
                    a=check(g,Cadical195)
                    b=check(g,Glucose4)
                    assert a==b==expected
                    print('reduce',r,p,int(brick),int(a),len(g),len(g.edges),A)
    print('PASS')
if __name__=='__main__':
    assert __debug__
    with (HERE/'variable.log').open('w',buffering=1) as sys.stdout:run()
