"""Sparse reduction, independent guard checks and bounded-radius DP tests."""
from itertools import combinations, product
from collections import Counter
from random import Random
from common import Model, nx, check_matching, graph, has_pm
from local import maximum, cone_decide, label_dp

def build(n,clauses,d=0,f=0,signs=None,paired=True):
    # (n variables, nonempty clauses, each variable at most once per clause).
    # For symbolic signs, a positive bit denotes a positive literal.
    m=len(clauses)
    assert n>=1 and m and all(C and len({abs(i) for i in C})==len(C) for C in clauses)
    r=n+m
    A=['a%d'%i for i in range(r)]
    B=['b%d'%i for i in range(r)]
    U=[['t%d.%d'%(i,b) for b in (0,1)] if i<n else ['u%d'%i] for i in range(r)]
    V=[['v%d'%i] if i<n else ['l%d.%d'%(i,j) for j in range(len(clauses[i-n]))] for i in range(r)]
    W,Z=sum(U,[]),sum(V,[])
    W+=['w%d'%i for i in range(len(Z)-len(W))]
    Z+=['z%d'%i for i in range(len(W)-len(Z))]
    L=['x']+B+W
    R=['y']+A+Z
    E={}
    for i in range(r):
        E['x',A[i]]=E[B[i],'y']=True
        if paired:
            E[B[i],A[i]]=True
        for u in U[i]:
            E[u,A[i]]=True
        for v in V[i]:
            E[B[i],v]=True
    for i,C in enumerate(clauses):
        for j,t in enumerate(C):
            v=V[n+i][j]
            if signs is None:
                E[U[abs(t)-1][int(t<0)],v]=True
            else:
                bit=signs[i,j]
                E[U[abs(t)-1][0],v]=bit
                E[U[abs(t)-1][1],v]=-bit
    idx=0
    for u,v in product(W,Z):
        if E.get((u,v)) is True:
            continue
        for _ in range(3):
            a,b='c%d'%idx,'r%d'%idx
            idx+=1
            L.append(b)
            R.append(a)
            on=-E[u,v] if (u,v) in E else True
            # If direct conflict is enabled the private edge just stays isolated.
            E[u,a]=E[b,v]=on
            E[b,a]=True
    x,y='x','y'
    for i in range(d):
        a,b='px%d'%i,'sx%d'%i
        L.append(b)
        R.append(a)
        E[x,a]=E[b,a]=True
        x=b
    for i in range(f):
        a,b='py%d'%i,'sy%d'%i
        L.append(b)
        R.append(a)
        E[b,y]=E[b,a]=True
        y=a
    return L,R,E,x,y


def facts(L,R,E):
    G=graph(L,R,E)
    planar,cert=nx.check_planarity(G)
    if planar:
        cert.check_structure()
    girth=nx.girth(G)
    core=max(nx.core_number(G).values())
    assert nx.is_bipartite(G) and nx.is_connected(G)
    assert len(nx.bipartite.maximum_matching(G,top_nodes={(0,i) for i in L}))==len(G)
    assert girth>=6 and core<=2
    return len(L),len(E),max(dict(G.degree()).values()),girth,core,planar


def symbolic(n,C,k,mode,paired=True,show=False):
    inst=Model()
    bits={(i,j):inst.var(('s',i,j)) for i,row in enumerate(C) for j in range(len(row))}
    # A NO formula must falsify some clause at every assignment.
    if mode in ('no','fixed','fail'):
        for h,T in enumerate(product([0,1],repeat=n)):
            bad=[]
            for i,row in enumerate(C):
                p=inst.var(('false',h,i))
                bad.append(p)
                for j,v in enumerate(row):
                    inst.cnf.append([-p,-bits[i,j] if T[abs(v)-1] else bits[i,j]])
            inst.cnf.append(bad)
    d,f=max(0,k-4) if k>=5 else int(k==4),int(k>=5)
    L,R,E,x,y=build(n,C,d,f,bits,paired)
    inst.witness(L,R,E,k)
    if mode in ('fixed','accept'):
        inst.cnf.extend([[inst.X[x]],[inst.Y[y]]])
    ok=inst.solve(str((n,C,k,mode,paired)),mode in ('accept','fail'),show=show)
    if ok:
        signed=[[abs(v) if bits[i,j] in inst.values else -abs(v) for j,v in enumerate(row)]
                for i,row in enumerate(C)]
        print(' signs',signed)
        # Compact by removing the dormant pairs and renumbering used paths.
        l,r,e,_,_=build(n,signed,d,f,paired=paired)
        print(' compact',facts(l,r,e))
        if mode=='fail':
            z=Model()
            z.witness(l,r,e,k)
            z.solve('compact unrestricted counterexample',True,show=True)


def planar_tests():
    rng=Random(22226)
    T=Counter()
    for n in range(1,7):
        for t in range(60):
            G=nx.empty_graph(2*n)
            G.add_edges_from((i,i+n) for i in range(n))
            E=[(i,n+j) for i,j in product(range(n),repeat=2) if i!=j]
            rng.shuffle(E)
            for u,v in E[:rng.randrange(min(2*n,len(E))+1)]:
                G.add_edge(u,v)
                if not nx.check_planarity(G)[0]:
                    G.remove_edge(u,v)
            ans,cert=nx.check_planarity(G)
            assert ans
            cert.check_structure()
            P=maximum(G)
            E={(i,v-n):True for i in range(n) for v in G[i]}
            for k in (2,3,4):
                ok=cone_decide(G,set(range(n)),P,k,label_dp,T)
                sat=Model()
                sat.witness(list(range(n)),list(range(n)),E,k)
                from pysat.solvers import Solver
                with Solver(name='cadical195',bootstrap_with=sat.cnf) as eng:
                    assert eng.solve()==ok
                T['DP vs unrestricted SAT']+=1
                T['YES']+=ok
            T['planar graphs']+=1
    # Unbounded-degree planar positive and negative families.
    for n in (8,16,32):
        for path in (False,True):
            G=nx.empty_graph(2*n)
            G.add_edges_from((i,i+n) for i in range(n))
            G.add_edges_from((0,n+j) for j in range(1,n))
            if path:
                G.add_edges_from((i,i+1+n) for i in range(1,n-1))
            ok,emb=nx.check_planarity(G)
            assert ok
            emb.check_structure()
            assert cone_decide(G,set(range(n)),maximum(G),3,label_dp,T)==path
            T['fans']+=1
    print('planar PASS',dict(T),flush=True)


def main():
    print('side edges maxdeg girth degeneracy planar')
    for n,C in [(1,[[1],[-1]]),(2,[[1,2],[-1],[2]]),
                (3,[[1,-2,3],[-1,2,-3]]),(3,[[1,2,3],[1,2,3],[-1,-2,-3]])]:
        for k in (3,5,6):
            print(n,C,k,facts(*build(n,C,max(0,k-4),int(k>=5))[:3]),flush=True)
    for mode in ('fixed','accept','fail'):
        symbolic(1,[[1],[1]],3,mode)
    symbolic(1,[[1],[1]],4,'fail')
    for k in (5,6):
        for mode in ('accept','no'):
            symbolic(1,[[1],[1]],k,mode)
    symbolic(1,[[1],[1]],5,'no',paired=False)
    for mode in ('accept','no'):
        symbolic(2,[[1,2],[1],[2]],5,mode)
    planar_tests()


if __name__=='__main__':
    main()
