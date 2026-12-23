from common import *
from itertools import product
def guard(n,C,d=1,copies=2,variant=0,signs=None):
    L=['x','G','p','B']
    R=['y','H','q','A']
    W=['w']+['t%d.%d'%(i,j) for i in range(n) for j in (0,1)]+['w%d'%i for i in range(len(C))]
    Z=['z']+['l%d.%d'%(i,j) for i,row in enumerate(C) for j in range(len(row))]+['z%d'%i for i in range(n)]
    W+=['e%d'%i for i in range(len(Z)-len(W))]
    Z+=['d%d'%i for i in range(len(W)-len(Z))]
    L+=W
    R+=Z
    E={}
    def join(U,V):
        for u,v in product(U,V):
            E[u,v]=True
    join(['x'],['A','q'])
    join(['G'],['q'])
    join(['p','B'],['y'])
    join(['p'],['H'])
    join(['B'],Z+['q'])
    join(W+['p'],['A'])
    for i in range(n):
        a,s='a%d'%i,'s%d'%i
        L.append(s)
        R.append(a)
        join(['x',s,'t%d.0'%i,'t%d.1'%i],[a])
        join([s],['H','z%d'%i])
    for i,row in enumerate(C):
        b,h='b%d'%i,'h%d'%i
        L.append(b)
        R.append(h)
        join([b],['y',h]+['l%d.%d'%(i,j) for j in range(len(row))])
        join(['G','w%d'%i],[h])
        for j,v in enumerate(row):
            l='l%d.%d'%(i,j)
            if signs is None:
                E['t%d.%d'%(abs(v)-1,int(v<0)),l]=True
            else:
                for bit in (0,1):
                    E['t%d.%d'%(abs(v)-1,bit),l]=signs[i,j]*(1-2*bit)
    for i,(u,v) in enumerate(product(W,Z)):
        for j in range(copies):
            a,r='c%d'% (copies*i+j),'r%d'%(copies*i+j)
            L.append(r)
            R.append(a)
            join([u,'G',r],[a])
            join([r],[v,'H'])
    if d:
        L.append('tip')
        R.append('qtip')
        join(['x','tip'],['qtip'])
    return L,R,E,W,Z

def test(G,k,show=True):
    L,R,E,W,Z=G
    m=Model()
    m.witness(L,R,E,k)
    ok=m.solve('guard',None,show=False)
    if ok and show:
        pairs=[e for e,l in m.M.items() if l in m.values]
        print('witness',check_matching(L,R,E,pairs),[(a,b) for a,b in pairs if not a.startswith('r') or a[1:]!=b[1:]])
        print(W,Z)
    return ok
if __name__=='__main__':
    for n,C in [(1,[[1],[-1]]),(2,[[1,2],[-1],[-2]])]:
        for d in [0,1]:
            test(guard(n,C,d),4)
        test(guard(n,C,0),3)
