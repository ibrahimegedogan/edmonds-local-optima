"""A systematic attack on the k=3 specialization of guard4, with cross-audits."""
from itertools import combinations,product
from common import check_matching,Model,graph
from guard4 import build,split
from audit_sparse import facts,arboricity,contains_K33
import networkx as nx


def moved(n,C):
    L,R,E,D,Z=build(n,C,0)
    s=facts(L,R,E)
    assert s[7] and s[3]==4
    M=[('x','a0'),('s0','H'),('b0','y'),('B','q')]
    M.extend(('s%d'%i,'a%d'%i) for i in range(1,n))
    def index(u,v):
        return str(2*(D.index(u)*len(Z)+Z.index(v)))
    hole=index('t0.0','z')
    second=index('t0.0','z0')
    M+=[('r'+hole,'z'),('G','c'+second),('r'+second,'z0')]
    exceptions={hole,second}
    rows=sorted(set(D)-{'b0'})
    cols=sorted(set(Z)-{'H','z','z0'})
    assert len(rows)==len(cols)
    for u,v in zip(rows,cols):
        j=index(u,v)
        exceptions.add(j)
        M.extend([(u,'c'+j),('r'+j,v)])
    M.extend((r,'c'+r[1:]) for r in L if r.startswith('r') and r[1:] not in exceptions)
    assert check_matching(L,R,E,M)==('p','c'+hole,4)
    return s


def checks():
    # Compare both structure recognizers with literal subgraph enumeration.
    L=R=list(range(3))
    for mask in range(1,512):
        E={(i,j) for i in L for j in R if mask>>(3*i+j)&1}
        G=graph(L,R,E)
        k=max(nx.core_number(G).values())
        assert contains_K33(G,{(0,u) for u in L})==(mask==511)
        a=max((G.subgraph(U).size()+s-2)//(s-1) for s in range(2,7) for U in combinations(G,s))
        assert arboricity(G,k)==a
    print('arboricity and K33 audit 511 nonempty 3x3 matrices')
    counts=0
    for n,pattern in [(1,[[1],[1]]),(2,[[1,2],[1],[2]]),(2,[[1,2]]*4)]:
        z=Model()
        signs={(i,j):z.var(('S',i,j)) for i,c in enumerate(pattern) for j in range(len(c))}
        z.witness(*build(n,pattern,0,signs)[:3],3)
        z.solve('free signs, unrestricted k=3 '+str(pattern),True)
        for bits in product([1,-1],repeat=len(signs)):
            vals=iter(bits)
            K=[[v*next(vals) for v in row] for row in pattern]
            moved(n,K)
            counts+=1
    print('systematic k3 witnesses over all signs',counts)
    for n,C in [(1,[[1],[-1]]),(3,[[1,2,3],[-1],[-2],[-3]])]:
        t,F=split(n,C)
        print('after split',moved(t,F))
        z=Model()
        z.witness(*build(t,F,0)[:3],3)
        z.solve('cloned unrestricted k=3',True)
    print('PASS')


if __name__=='__main__':
    checks()
