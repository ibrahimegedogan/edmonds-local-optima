from structure import nx,edge,mm,ge,without
from random import Random
from itertools import combinations

def flexible(t):
    g=nx.path_graph(2*t)
    a=lambda i:2*i-2
    b=lambda i:2*i-1
    x,y=2*t,2*t+1
    g.add_edges_from((a(i),a(i+2)) for i in range(1,t-1))
    g.add_edges_from((b(i),a(i+2)) for i in range(2,t-1))
    g.add_edges_from([(x,y),(x,b(t)),(y,b(t-1)),(y,a(t-1))])
    return g

def switches():
    # A residual four-cycle, the extra edge 89, and competing restorations.
    g=nx.path_graph(8)
    g.add_edges_from([(1,3),(2,4),(2,6),(3,8),(5,9),(7,9),(8,9),(3,6),(7,8)])
    return g

def splice(a,b):
    # Tight cut joining two odd shores. An even cycle on the left makes it tight.
    g=nx.disjoint_union(a,b)
    i,j=0,len(a)
    X,Y=sorted(g[i]),sorted(g[j])
    g.remove_nodes_from([i,j])
    g.add_edges_from((x,y) for x in X for y in Y)
    return nx.convert_node_labels_to_integers(g)

def targeted():
    yield 'switch',switches()
    yield 'prism',nx.circular_ladder_graph(3)
    yield 'petersen',nx.petersen_graph()
    yield 'dodecahedron',nx.dodecahedral_graph()
    yield 'K4',nx.complete_graph(4)
    yield 'K6',nx.complete_graph(6)
    for k in (3,5,7,9):
        yield 'wheel'+str(k),nx.wheel_graph(k+1)
        yield 'prism'+str(k),nx.circular_ladder_graph(k)
        yield 'odd'+str(k),nx.cycle_graph(k)
        yield 'splice'+str(k),splice(nx.cycle_graph(6),nx.wheel_graph(k+1))
    for q in (1,3,6):
        g=nx.disjoint_union_all([nx.cycle_graph(3) for _ in range(q+1)])
        apex=len(g)
        g.add_edges_from((3*i,apex) for i in range(q+1))
        yield 'triangles'+str(q),g
    for t in (3,6,9):
        g=flexible(t)
        yield 'padded'+str(t),nx.disjoint_union(g,nx.path_graph(2))
    g=nx.path_graph(10)
    g.add_edge(2,4)
    g.add_edges_from((1,i) for i in range(10,110))
    yield 'twins100',g

def seeded(seed=814733):
    r=Random(seed)
    for i in range(90):
        N=r.choice([8,9,10,11,12,13,14,15,16])
        g=nx.path_graph(N)
        g.add_edge(0,2)
        density=r.choice([.025,.09,.16,.23])
        for x,y in combinations(range(N),2):
            if r.random()<density: g.add_edge(x,y)
        yield 'seed'+str(i),g
