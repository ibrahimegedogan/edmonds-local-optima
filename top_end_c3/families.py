from common import *

def strip(k):
    """k >= 1. Potentials are doubled in the construction."""
    blocks=[[1,1,-1,-1,3]]+[[-1,3]]*k+[[1,1,-1,-1,3]]
    D=[(i,x) for i,B in enumerate(blocks) for x in B]
    g=nx.Graph()
    g.add_nodes_from(range(len(D)))
    g.add_edges_from((a,b) for a,b in combinations(g,2)
                     if D[a][1]+D[b][1]>=2*abs(D[a][0]-D[b][0]))
    W={(r+i,r+j) for r in [0,len(g)-5] for i,j in [(0,1),(2,4)]}
    W.update((5+2*i,6+2*i) for i in range(k))
    assert len(W)*2==len(g)-2 and sum(x for i,x in D)-2*(k+1)==4
    return g,W

def ports(pocket=False):
    g=nx.Graph()
    r=[0,0,1,1,1,2,2,2]
    c=[0,0,0,1,1,1,2,2]
    g.add_edges_from((i,j+8) for i,a in enumerate(r) for j,b in enumerate(c) if a>=b)
    W={(i,i+6) for i in range(2,8)}
    if pocket:
        g.add_edge(16,17)
        g.add_edges_from(product(range(8),(16,17)))
        W.update([(0,16),(1,17)])
    else:
        g.add_edge(0,1)
        W.add((0,1))
    return g,W

def degree():
    g=nx.complete_graph(8)
    g.remove_edge(0,1)
    return g,{(2,3),(4,5),(6,7)}

def strip_test():
    from verify import isbrick
    for k in [1,2,3,4,5,6,7,8,10,15,20]:
        g,W=strip(k)
        assert isbrick(g) and maximum_score(g,W)==2 and not nx.check_planarity(g)[0]
        print('strip',k,len(g),len(g.edges),nx.node_connectivity(g),maximum_score(g,W),sorted(W))
    for g,W in [ports(),ports(True),degree()]:
        assert maximum_score(g,W)==2 and len(W)==len(mm(g))-1
        print('sharp',len(g),len(g.edges),sorted(W))
    print('PASS')

if __name__=='__main__':
    assert __debug__
    with (HERE/'families.log').open('w',buffering=1) as sys.stdout:strip_test()
