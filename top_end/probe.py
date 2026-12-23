"""Search for limits of the counting argument outside bipartite graphs."""
from itertools import combinations
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc
import networkx as nx
from algorithms import overlap,matching,allowed

def probe(n,h,k):
    I=IDPool()
    s=Cadical195()
    V=set(range(2*n))
    E=list(combinations(sorted(V),2))
    M=[(2*i+1,2*i+2) for i in range(n-h-1)]+[(2*i,2*i+1) for i in range(n-h,n)]
    F=[(2*i,2*i+1) for i in range(n-h)]
    for e in M+F:
        s.add_clause([I.id(e)])
    def incident(e,x):
        return x in e
    for i,e in enumerate(M):
        for f in E:
            s.add_clause([-I.id((i,f)),I.id(f)])
        s.add_clause([-I.id(i),I.id((i,e))])
        for v in V:
            s.append_formula(CardEnc.equals([I.id((i,f)) for f in E if incident(f,v)],1,vpool=I))
    s.append_formula(CardEnc.atleast([I.id(i) for i in range(n-1)],k,vpool=I))
    # Fix off-path matched edges as the last h edges. F is completed by them.
    for i in range(n-h):
        for j in range(i+1,n-h):
            s.add_clause([-I.id((2*i,2*j+1))])
    r=0
    while s.solve():
        r+=1
        pos=set(s.get_model())
        g=nx.Graph()
        g.add_nodes_from(V)
        g.add_edges_from(e for e in E if I.id(e) in pos)
        N=matching(g,lambda e:int(e in M))
        if len(set(M)&N)<=h:
            assert len(allowed(g,N)&set(M))>=k
            print(n,h,k,'SAT',r,sorted(g.edges),flush=True)
            break
        s.add_clause([-I.id(e) for e in N if e not in M])
    else:
        print(n,h,k,'UNSAT',r,flush=True)
    s.delete()

if __name__=='__main__':
    for n in range(4,9):
        probe(n,1,min(n-1,4))
