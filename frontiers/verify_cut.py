"""An XP algorithm in the number of crossing edges required at a terminal cut."""
from itertools import combinations,product
from random import Random
from collections import Counter
from common import nx,graph,Model
from audit_sparse import facts,concrete
from verify_components import exact


def matching(L,R,E):
    if len(L)!=len(R):
        return None
    H=graph(L,R,E)
    P=nx.bipartite.maximum_matching(H,top_nodes={(0,i) for i in L})
    if len(P)!=len(H):
        return None
    return {i:j for (k,i),(_,j) in P.items() if k==0}


def cut(L,R,E,x,y):
    if (x,y) in E:
        return None
    rows=set(L)-{x}
    cols=set(R)-{y}
    H={(i,j) for i,j in E if i!=x and j!=y}
    P=matching(rows,cols,H)
    if P is None:
        return None
    A={v for u,v in E if u==x}
    B={u for u,v in E if v==y}
    D=nx.DiGraph()
    D.add_nodes_from(['s','t'])
    inf=len(L)+1
    for v in A:
        D.add_edge('s',(1,v),capacity=inf)
    for u in B:
        D.add_edge((0,u),'t',capacity=inf)
    for u,v in H:
        D.add_edge((0,u),(1,v),capacity=inf)
    for u,v in P.items():
        D.add_edge((1,v),(0,u),capacity=1)
    g,(S,_)=nx.minimum_cut(D,'s','t')
    I={u for u in rows if (0,u) in S}
    J={v for v in cols if (1,v) in S}
    assert len(J)-len(I)==g and A<=J and not B&I
    assert not any(i in I and j not in J for i,j in H)
    return rows,cols,H,A,B,I,J,g


def decide(data):
    if data is None:
        return False
    rows,cols,H,A,B,I,J,g=data
    cross=sorted((i,j) for i,j in H if i not in I and j in J)
    for F in combinations(cross,g):
        left={i for i,j in F}
        right={j for i,j in F}
        if len(left)!=g or len(right)!=g:
            continue
        T={i for i,j in F if j in A}
        U={j for i,j in F if i in B}
        if any((i,j) in H for i,j in product(T,U)):
            continue
        D={(i,j) for i,j in H if i not in left and j not in right
           and ((i in I)==(j in J))
           and not (j in A and any((i,v) in H for v in U))
           and not (i in B and any((u,j) in H for u in T))}
        if matching(rows-left,cols-right,D) is not None:
            return True
    return False


def bundle(t):
    # t disjoint five-edge paths with the same endpoints
    L=['x']+['u%d'%i for i in range(t)]+['b%d'%i for i in range(t)]
    R=['y']+['a%d'%i for i in range(t)]+['v%d'%i for i in range(t)]
    E={}
    for i in range(t):
        u,b=L[1+i],L[1+t+i]
        a,v=R[1+i],R[1+t+i]
        for e in [('x',a),(u,a),(u,v),(b,v),(b,'y')]:
            E[e]=True
    return L,R,E


def main():
    counts=Counter()
    rng=Random(8123)
    for n in range(1,7):
        V=list(range(n))
        off=[(i,j) for i,j in product(V,V) if i!=j]
        for t in range(1<<len(off) if n<=3 else 180):
            E={(i,i) for i in V}
            E.update(e for i,e in enumerate(off) if ((t>>i)&1 if n<=3 else rng.random()<0.42))
            expected=exact(V,E)
            for x,y in product(V,V):
                probe=cut(V,V,E,x,y)
                if probe is not None:
                    I,J,g=probe[-3:]
                    # independent enumeration of every candidate inner row set
                    choices=sorted(probe[0]-probe[4])
                    best=min(len(probe[3]|{j for i,j in probe[2] if i in subset})-len(subset)
                             for z in range(1+len(choices)) for subset in combinations(choices,z))
                    assert best==g
                    counts['gap '+str(g)]+=1
                assert decide(probe)==(expected.get((x,y),0)>3)
                counts['free pair tests']+=1
    print(dict(counts))
    print('facts: n m maximum_degree girth degeneracy arboricity contains_K33 PM planar connected')
    for t in (2,3,6,12,24):
        data=bundle(t)
        assert cut(*data,'x','y')[-1]==t
        for k in (3,4):
            concrete('five-edge bundle '+str(t),data,k,False)
    print('PASS')


if __name__=='__main__':
    main()
