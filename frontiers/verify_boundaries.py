"""Four-cycle-free distributed guards and the unique-short-path algorithm."""
from random import Random
from itertools import product
from common import Model,nx,graph
from audit_sparse import facts,concrete
from verify_sparse import build
from verify_cut import matching


def distributed(n,C):
    # Keep copy number zero of each three-path, then put one guard at
    # each target. Names retain their original indices for traceability.
    L,R,E,x,y=build(n,C,1,0)[:5]
    L=[i for i in L if i[0]!='r' or int(i[1:])%3==0]
    R=[i for i in R if i[0]!='c' or int(i[1:])%3==0]
    E={(u,v):True for u,v in E if u in L and v in R}
    guards=set()
    for u,v in list(E):
        if u[0]!='r' or v[0]=='c':
            continue
        g,q='G'+v,'Q'+v
        if g not in guards:
            guards.add(g)
            L.append(g)
            R.append(q)
            E['x',q]=E[g,q]=True
        E[g,'c'+u[1:]]=True
    return L,R,E


def unique(data,k):
    L,R,E=data
    G=graph(L,R,E)
    for x,y in product(L,R):
        if (x,y) in E:
            continue
        I,J=set(L)-{x},set(R)-{y}
        H={(u,v) for u,v in E if u in I and v in J}
        try:
            p=nx.shortest_path(G,(0,x),(1,y))
        except nx.NetworkXNoPath:
            p=[]
        if len(p)>2*k or not p:
            if matching(I,J,H) is not None:
                return True
            continue
        for j in range(1,len(p)-1,2):
            if matching(I,J,H-{(p[j+1][1],p[j][1])}) is not None:
                return True
    return False


def main():
    print('facts: n m maximum_degree girth degeneracy arboricity contains_K33 PM planar connected')
    for n,C in [(1,[[1],[-1]]),(2,[[1,2],[-1],[-2]]),(1,[[1],[1]])]:
        D=distributed(n,C)
        print('distributed',C)
        assert facts(*D)[3:8]==(6,2,2,False,True)
        concrete('distributed',D,4,None,True)
    rng=Random(4932)
    for k in (3,4):
        yes=0
        for i in range(50):
            n=rng.randint(2,14)
            V=list(range(n))
            E={(j,j):True for j in V}
            if i%2==0 and n>=2*k:
                E.update({(j,(j+1)%n):True for j in V})
            K=[uv for uv in product(V,V) if uv not in E]
            rng.shuffle(K)
            for u,v in K[:rng.randrange(2*n)]:
                G=graph(V,V,E)
                if nx.single_source_shortest_path_length(G,(0,u),cutoff=4*k-2).get((1,v)) is None:
                    E[u,v]=True
            data=V,V,E
            assert facts(*data)[3]>=4*k
            ans=unique(data,k)
            concrete('unique '+str(i),data,k,ans)
            yes+=ans
        print('unique test',k,yes,'YES of 50')
    print('PASS')


if __name__=='__main__':
    main()
