"""One-sided guarding for k=4. No imports from the old reduction."""
from common import Model, check_matching, graph, nx
from itertools import product


def build(n,C,d=1,signs=None,copies=2):
    m=len(C)
    W=['t%d.%d'%(i,j) for i in range(n) for j in (0,1)]
    Z=['l%d.%d'%(i,j) for i,row in enumerate(C) for j in range(len(row))]
    add=len(Z)-m-n
    W+=['w%d'%i for i in range(add)]
    Z+=['f%d'%i for i in range(-add)]
    Z+=['z%d'%i for i in range(n)]+['z','H']
    b=['b%d'%i for i in range(m)]
    L=['x','G','B','p']+W+b
    R=['y','q']+Z
    E={('x','q'):True,('G','q'):True,('B','q'):True,('p','y'):True,('p','H'):True}
    for v in Z:
        E['B',v]=True
    for i in range(n):
        a,s='a%d'%i,'s%d'%i
        L.append(s)
        R.append(a)
        for u in ['x',s,'t%d.0'%i,'t%d.1'%i]:
            E[u,a]=True
        E[s,'H']=E[s,'z%d'%i]=True
    for i,row in enumerate(C):
        E[b[i],'y']=True
        for j,t in enumerate(row):
            l='l%d.%d'%(i,j)
            E[b[i],l]=True
            if signs is None:
                E['t%d.%d'%(abs(t)-1,int(t<0)),l]=True
            else:
                for bit in (0,1):
                    E['t%d.%d'%(abs(t)-1,bit),l]=signs[i,j]*(1-2*bit)
    for i,(u,v) in enumerate(product(W+b,Z)):
        for j in range(copies):
            a,r='c%d'%(copies*i+j),'r%d'%(copies*i+j)
            L.append(r)
            R.append(a)
            E[u,a]=E['G',a]=E[r,a]=E[r,v]=True
    if d:
        L.append('tip')
        R.append('qtip')
        E['x','qtip']=E['tip','qtip']=True
    assert len(L)==len(R)
    return L,R,E,W+b,Z


def split(n,C):
    """Replace occurrences of a variable by cyclically ordered clones."""
    inds=[[] for _ in range(n)]
    fresh=0
    out=[]
    for row in C:
        out.append([])
        for t in row:
            fresh+=1
            inds[abs(t)-1].append(fresh)
            out[-1].append(fresh if t>0 else -fresh)
    for xs in inds:
        if len(xs)>1:
            out.extend([[-i,j] for i,j in zip(xs,xs[1:]+xs[:1])])
    return fresh,out


def test(n,C,goal):
    g=build(n,C)
    M=Model()
    M.witness(*g[:3],4)
    print('n,c,side,degeneracy',n,len(C),len(g[0]),max(nx.core_number(graph(*g[:3])).values()))
    if M.solve('free',None):
        pairs=[(u,v) for (u,v),z in M.M.items() if z in M.values]
        print(check_matching(*g[:3],pairs),[(u,v) for u,v in pairs if not u.startswith('r') or u[1:]!=v[1:]])
        assert goal
    else:
        assert not goal


if __name__=='__main__':
    for n,C in [(1,[[1],[-1]]),(2,[[1,2],[-1],[-2]]),(1,[[1],[1]])]:
        test(n,C,C==[[1],[1]])
        test(*split(n,C),C==[[1],[1]])
