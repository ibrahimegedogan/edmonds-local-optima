"""Projective-plane incidence graphs, exact pair choices, and uniform Hall checks."""
from itertools import product, combinations
from random import Random
from common import Model, nx, graph, check_matching
from audit_sparse import facts

def plane(q):
    # Prime fields, and GF(4) in the binary basis 1,t with t^2=t+1.
    def mul(a,b):
        if q!=4:
            return a*b%q
        return ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))[a][b]
    def add(a,b):
        return a^b if q==4 else (a+b)%q
    V=[(1,i,j) for i,j in product(range(q),repeat=2)]+[(0,1,i) for i in range(q)]+[(0,0,1)]
    E={(i,j):True for i,u in enumerate(V) for j,v in enumerate(V)
       if add(add(mul(u[0],v[0]),mul(u[1],v[1])),mul(u[2],v[2]))==0}
    n=len(V)
    return list(range(n)),list(range(n)),E


def trial(data,seed,attempts):
    rng=Random(seed)
    L,R,E=data
    y=x=0  # the two copies of (1,0,0) are nonincident
    N={i:{j for u,j in E if u==i} for i in L}
    J={j:{i for i,v in E if v==j} for j in R}
    assert (x,y) not in E
    hit=res=0
    for _ in range(attempts):
        M=[(rng.choice(sorted(J[a]-J[y]-{x})),a) for a in sorted(N[x])]
        bad={y}|N[x]|set.union(*(N[u] for u,a in M))
        for u in sorted(J[y]):
            if not N[u]-bad:
                break
            M.append((u,rng.choice(sorted(N[u]-bad))))
        else:
            hit+=1
            W=set(L)-{x}-{u for u,v in M}
            Z=set(R)-{y}-{v for u,v in M}
            H=graph(W,Z,[(u,v) for u,v in E if u in W and v in Z])
            P=nx.bipartite.maximum_matching(H,top_nodes={(0,i) for i in W})
            if len(P)==len(H):
                res+=1
                M.extend((u,v) for (i,u),(j,v) in P.items() if i==0)
                assert check_matching(L,R,E,M)==(x,y,4)
    return hit,res


def run():
    print('facts: n m maximum_degree girth degeneracy arboricity contains_K33 PM planar connected')
    for q in [2,3,4,5,7,11,13,17]:
        data=plane(q)
        n=q*q+q+1
        info=facts(*data)
        print('q',q,info,flush=True)
        assert info[:5]==(n,n*(q+1),q+1,6,q+1) and info[6:8]==(False,True)
        for k in ([3,4] if q<=3 else [3]):
            m=Model()
            m.witness(*data,k)
            m.solve('PG('+str(q)+') k='+str(k),False if k==4 else None)
        print('500 random pair trials, rectangle successes, PM completions',trial(data,123+q,500))
    print('PASS')


if __name__=='__main__':
    run()
