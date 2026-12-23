"""Stress the delicate parts not probed by the tiny exhaustions."""
from itertools import product
from random import Random
from common import nx, Model, check_matching
from local import short, ball, pack_decide, maximum
from verify_wall import build as wall, surplus
from verify_sparse import build as sparse
from collections import Counter


def long_runs():
    # P alternates along a long path or cycle. Attach all extra leaves
    # to vertices on the same shore so that nu stays unchanged.
    rng=Random(310)
    ncases=0
    for cycle,delta,a,k in product([0,1],[0,1,2],[1,2,3],[1,2,3]):
        D=2*k-1
        # actual max ball in this family is much smaller than the degree bound
        b=(2*D+1)+delta
        f=delta+2*a
        h=2*a*(f*b+1)
        H=(delta*b+1)*h
        G=nx.path_graph(2*H)
        if cycle:
            G.add_edge(0,2*H-1)
        for i,u in enumerate(rng.sample(range(H),delta)):
            G.add_edge(2*H+i,2*u)
        F=set(range(2*H,2*H+delta))
        # P covers the smaller shore, so is maximum.
        mate={i:i^1 for i in range(2*H)}
        avoid=ball(G,F,D)
        run=[]
        for i in range(0,2*H,2):
            if i in avoid or i+1 in avoid:
                run=[]
            else:
                run.append(i)
                if len(run)==h:
                    break
        assert len(run)==h
        for j in range(2*a):
            block=run[j*(f*b+1):(j+1)*(f*b+1)]
            candidates=[i for i in block if not {i,i+1}&avoid]
            u=rng.choice(candidates)+j%2
            F.add(u)
            avoid|=ball(G,[u],D)
            if j%2==0:
                start=u
            else:
                del mate[start],mate[u]
                for w in range(start+1,u,2):
                    mate[w],mate[w+1]=w+1,w
        assert len(mate)==2*(H-a) and G.nodes-mate.keys()==F
        assert all(mate[v]==u and G.has_edge(u,v) for u,v in mate.items())
        assert not short(G,F,mate,k)
        ncases+=1
    print('long separated segment constructions',ncases,flush=True)
    # Properly disjoint candidate supports, so the greedy family is not
    # a single enumeration of the entire graph.
    stats=Counter()
    for i in range(1,5):
        G=nx.disjoint_union_all([nx.path_graph(4)]*i+[nx.complete_graph(2)]*2)
        for a in range(1,i+2):
            assert pack_decide(G,maximum(G),a,1,stats)==(a<=i)
    print('disconnected packing',dict(stats),flush=True)


def groups():
    for n,C in [(1,[[1],[1]]),(2,[[1,2],[1],[2]])]:
        for mode in ('both','source','target','neither'):
            m=Model()
            signs={(i,j):m.var(('bit',i,j)) for i,row in enumerate(C) for j in range(len(row))}
            L,R,E,x,y=sparse(n,C,signs=signs)
            m.witness(L,R,E,5 if mode=='neither' else 4)
            m.cnf.append([m.X[x] if mode in ('both','source') else -m.X[x]])
            m.cnf.append([m.Y[y] if mode in ('both','target') else -m.Y[y]])
            m.solve('signs free, base table violation '+str((n,mode)),False)
    # A simple formula with one variable of each sign, plus a second
    # variable. Force k=3 and free ends on the base, with no SAT assignment.
    L,R,E,x,y=sparse(2,[[1,2],[-1],[-2]])
    m=Model()
    m.witness(L,R,E,3)
    m.cnf.extend([[m.X[x]],[m.Y[y]]])
    m.solve('fixed ends negative',False)


def arithmetic():
    for k,h,c in product(range(3,12),range(1,40),range(1,5)):
        s=max(2,h**c)
        n=2*h+k*s
        assert n//k-(s-1)==1+2*h//k
        assert (n-1)//k-1-(s-1)==(2*h-1)//k
    for k in (3,4,5):
        for e in range(k+1):
            for z in (False,True):
                L,R,E,s,lift=wall(1,1,k,e,{(0,0):z})
                assert check_matching(L,R,E,lift([0],[0]))==('x','y',k+z)
                surplus(L,R,E,s-1)
    print('1404 warmup identities, 30 more exact wall cuts/lifts across all residues')


if __name__=='__main__':
    long_runs()
    groups()
    arithmetic()
    print('PASS')
