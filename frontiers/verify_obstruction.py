"""A systematic obstruction for the zero-tail and one-tail sparse attempts."""
from itertools import product
from common import check_matching, graph, nx
from verify_sparse import build


def lift(L,R,E,n,C,d,assignment=None):
    a=[i for i in R if i.startswith('a')]
    b=[i for i in L if i.startswith('b')]
    W=[u for u in L if u.startswith(('u','t','w'))]
    Z=[v for v in R if v.startswith(('l','v','z'))]
    middle={u:v for u,v in E if u.startswith('r') and v.startswith('c')}
    routes={}
    for u,v in E:
        if u in W and v.startswith('c'):
            r='r'+v[1:]
            z,=[w for s,w in E if s==r and w!=v]
            routes[u,z]=r
    M=[]
    def use(u,v,outer=True):
        r=routes[u,v]
        c=middle.pop(r)
        if outer:
            M.append((u,c))
        M.append((r,v))
        return c

    if assignment is None:
        # The first clause and its first occurrence witness the obstruction.
        M.extend((b[i],a[i]) for i in range(len(a)) if i!=n)
        M.extend([(b[n],'y'),('u%d'%n,a[n])])
        W.remove('u%d'%n)
        z='l%d.0'%n
        lit=C[0][0]
        u='t%d.%d'%(abs(lit)-1,int(lit>0))
        target=use(u,z,False)
        use(u,'v0')
        W.remove(u)
        Z.remove(z)
        Z.remove('v0')
    else:
        target='y'
        for i in range(len(a)):
            if i<n:
                u='t%d.%d'%(i,assignment[i])
                v='v%d'%i
            else:
                u='u%d'%i
                clause=C[i-n]
                j=next((j for j,t in enumerate(clause) if assignment[abs(t)-1]==int(t>0)),0)
                v='l%d.%d'%(i,j)
            W.remove(u)
            Z.remove(v)
            M.extend([(u,a[i]),(b[i],v)])
    assert len(W)==len(Z)
    for u,v in zip(W,Z):
        if (u,v) in E:
            M.append((u,v))
        else:
            use(u,v)
    M.extend(middle.items())
    source='x'
    for i in range(d):
        M.append((source,'px%d'%i))
        source='sx%d'%i
    return (source,target),M


def main():
    tested=positive=negative=0
    for n,pattern in [(1,[[1],[1]]),(2,[[1,2],[1],[2]]),(3,[[1,2,3],[1,-3]])]:
        for bits in product((-1,1),repeat=sum(map(len,pattern))):
            it=iter(bits)
            C=[[next(it)*abs(i) for i in row] for row in pattern]
            for d in (0,1):
                L,R,E,_,_=build(n,C,d)
                G=graph(L,R,E)
                assert not nx.check_planarity(G)[0] and nx.girth(G)==6
                assert max(nx.core_number(G).values())==2
                terminals,M=lift(L,R,E,n,C,d)
                assert check_matching(L,R,E,M)==(*terminals,4+d)
                tested+=1
                for T in product((0,1),repeat=n):
                    sat=all(any(T[abs(i)-1]==int(i>0) for i in row) for row in C)
                    terminals,M=lift(L,R,E,n,C,d,T)
                    assert check_matching(L,R,E,M)==(*terminals,3+d+int(sat))
                    positive+=sat
                    negative+=not sat
    print('PASS systematic unintended endpoints',tested,'satisfying lifts',positive,
          'unsatisfying lifts',negative)


if __name__=='__main__':
    main()
