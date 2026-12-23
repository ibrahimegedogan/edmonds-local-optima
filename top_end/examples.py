"""Obstructions, positive controls and the extension of the SAT examples."""
import networkx as nx
from algorithms import edge,allowed,matching,overlap,peel,bip_cost,top_bip,general_one
from verify import direct
from sat import match_sat,Cadical195,Glucose4

def family(t):
    assert t>=3
    a=lambda i:2*i-2
    b=lambda i:2*i-1
    x,y=2*t,2*t+1
    g=nx.Graph()
    g.add_edges_from((a(i),b(i)) for i in range(1,t+1))
    M=frozenset([(b(i),a(i+1)) for i in range(1,t)]+[(x,y)])
    g.add_edges_from(M)
    g.add_edges_from((a(i),a(i+2)) for i in range(1,t-1))
    g.add_edges_from((b(i),a(i+2)) for i in range(2,t-1))
    g.add_edges_from([(x,b(t)),(y,b(t-1)),(y,a(t-1))])
    return g,M

if __name__=='__main__':
    assert __debug__
    for t in [3,4,5,6,7,8,9,10,15,24]:
        g,M=family(t)
        F=matching(g)
        assert len(F)==t+1 and len(allowed(g,F))==len(g.edges)
        assert overlap(g,M)==1 and not nx.is_bipartite(g)
        if t<=7:
            D=dict(direct(g))
            assert D[M]==t and sum(len(P)==t+1 for P in D)==t
            for engine in (Cadical195,Glucose4):
                assert match_sat(g,t,t,engine)[0] is None
                assert match_sat(g,t,t-1,engine)[0] is not None
        print('t',t,'all allowed',len(g.edges),'cost',t,'planar check',nx.check_planarity(g)[0])
    g=nx.path_graph(6)
    g.add_edges_from([(6,7),(0,7),(5,6)])
    M=peel(g,{0,2,4,6},[(6,7)])
    assert bip_cost(g,{0,2,4,6},M)==2
    assert not top_bip(g,2)
    print('C8: deleted-pair cost 3, true cost 2, NO')
    g=nx.path_graph(4)
    g.add_edges_from([(0,2),(1,3)])
    assert general_one(g) and dict(direct(g))[frozenset({(1,2)})]==2
    print('K4 minus edge: no leaf, cost 2')
    # Small covers with many unmatched twins.
    for a in range(2,4):
        h=nx.complete_bipartite_graph(a,30)
        assert not top_bip(h,a-1)
    print('Dense twin families passed')
    print('PASS')
