from check import *
from torso import localized, prescribed


def control(n):
    g=nx.path_graph(n)
    g.add_edge(2,4)
    m=tuple((i,i+1) for i in range(1,n-1,2))
    if n==10:
        g.add_edge(1,9)
        ms=[m]
    else:
        g.add_edges_from([(11,12),(13,1),(12,13),(13,14),(14,15),(15,12)])
        ms=[m+((12,13),(14,15)),m+((12,15),(13,14))]
    validate(g)
    assert not nx.is_bipartite(g)
    d,a,c=ge(g,n-1)
    print("graph",sorted(g.edges),"D A C",sorted(d),sorted(a),sorted(c))
    assert c==set(range(n,len(g)))
    for i,z in enumerate(ms):
        p=shortest(g,0,n-1,z)
        w=shortest(g,0,n-1,z,walk=True)
        print("M",z,"simple",p,"walk control",w)
        assert len(p)==n and len(w)==n-2+2*i
    ks=list(range(1,n//2+1))
    t=exact(g,ks)
    print("feasible YES pairs by k",{k:len(s) for k,s in t.items()})
    print("solver calls / path clauses",two_sat(g,ks,t,list(combinations(range(len(g)),2)),
            [(0,n-1,z,n//2) for z in ms]))
    for k in ks:
        assert prescribed(g,0,n-1,k)==((0,n-1) in t[k])
        assert localized(g,n-1,k)==any(n-1 in p for p in t[k])


def remote(k,q):
    base=nx.path_graph(4)
    base.add_edges_from([(3,4),(3,5)])
    cyc=[(4+i,4+(i+1)%(2*q)) for i in range(2*q)]
    base.add_edges_from(cyc)
    h=[]
    for e in [q,q+1]:
        g=base.copy()
        g.remove_edge(*cyc[e])
        validate(g)
        assert not nx.is_bipartite(g)
        D,A,C=ge(g,3)
        assert (D,A,C)==({0,2},{1},set(range(4,4+2*q)))
        r=2*k
        assert min(nx.shortest_path_length(base,3,v) for v in cyc[e])>r
        local=nx.ego_graph(g,3,radius=r)
        M,=list(matchings(g,C))
        ok=pm(g.subgraph(C),(4,5))
        assert ok==((4,5) in M)
        h.append((set(local.nodes),set(map(lambda p:edge(*p),local.edges)),ok))
        assert len(shortest(g,0,3,M+((1,2),)))==4
        if q<=13:
            truth=exact(g,[3,4])
            print("remote two solvers",k,q,e,two_sat(g,[3,4],truth,[(0,3)]))
    assert h[0][:2]==h[1][:2] and h[0][-1]!=h[1][-1]
    print("remote k,q,decision on (4,5)",k,q,h[0][-1],h[1][-1])


def grid(m,k):
    # Row r and column j. Split each grid vertex into input/output ports.
    g=nx.path_graph(4)
    def v(r,j):
        return 4+2*(m*r+j)
    for r in range(2*m):
        for j in range(m):
            u=v(r,j)
            g.add_edge(u,u+1)
            if r+1<2*m:
                g.add_edge(u+1,v(r+1,j))
            if j+1<m:
                g.add_edge(u+1,v(r,j+1))
    K=set(g)-set(range(4))
    terminals=[]
    first=[]
    for i in range(2*m):
        start=len(g)
        first.append(start)
        t=start+2*k-1
        terminals.append(t)
        nx.add_path(g,[3]+list(range(start,t+1)))
        g.add_edge(t,v(i,0) if i<m else v(i,m-1)+1)
        if (i%m)%2:
            g.add_edge(first[-2],first[-1])
    validate(g)
    assert not nx.is_bipartite(g)
    D,A,C=ge(g,3)
    assert D=={0,2} and A=={1}
    assert K==C-set(nx.single_source_shortest_path_length(g,3,cutoff=2*k))
    assert nx.is_connected(g.subgraph(K))
    assert set(nx.node_boundary(g,K))==set(terminals)
    valid=0
    for mask in range(1<<(2*m)):
        S={u for i,u in enumerate(terminals) if mask>>i&1}
        ok=pm(g.subgraph(K|S))
        assert ok==(len(S.intersection(terminals[:m]))==len(S.intersection(terminals[m:])))
        valid+=ok
    print("grid m,k,N,ports,masks,valid",m,k,len(g),len(terminals),1<<(2*m),valid)


def family(r):
    x,y=0,1
    T=list(range(2,r+4))
    S=list(range(r+4,4*r+4))
    g=nx.Graph()
    g.add_edges_from((v,t) for t in T for v in S+[x,y])
    g.add_edges_from(combinations(S,2))
    validate(g,False)
    p=len(T)
    z=list(zip(T,S))+list(zip(S[p::2],S[p+1::2]))
    assert len(shortest(g,x,y,z))==6
    total=0
    def rec(free,tail,d):
        nonlocal total
        if d==0:
            total+=1
            assert pm(g.subgraph(free))
            return
        for i,(u,v) in enumerate(tail):
            if u in free and v in free:
                rec(free-{u,v},tail[i+1:],d-1)
    if r<=2:
        rec(set(g),list(g.edges),r)
        truth=exact(g,[2,3])
        print("r",r,"all extensions",total,"SAT",two_sat(g,[2,3],truth,[(0,1)],[(x,y,z,3)]))
    else:
        print("r",r,"constructed cost",len(shortest(g,x,y,z))//2)


if __name__=="__main__":
    control(10)
    control(12)
    for k in (3,4):
        for q in (2*k+5,64):
            remote(k,q)
    for m in range(2,6):
        grid(m,3)
    for r in (1,2,3,5,10):
        family(r)
    print("PASS")

