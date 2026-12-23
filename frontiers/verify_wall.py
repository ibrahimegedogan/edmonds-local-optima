"""Run with Python 3.12. No input files. SAT input bits are existential."""
from itertools import combinations, product
from common import Model, nx, check_matching, graph, has_pm
from pysat.card import CardEnc


def build(h,p,k,e,A,broken=False):
    # Names x,y; prefix groups X,C; endpoints Q,P; core labels 0..2s+e-1.
    d = k-3
    b = e+1
    w = h+1
    s = b*h*(w+1)
    t = b*(p*w+h-p)
    Q = ['Q'+str(i) for i in range(s)]
    P = ['P'+str(i) for i in range(s)]
    X = [['x']]+[['X%d.%d'%(i,j) for j in range(s)] for i in range(1,d+1)]
    C = [[]]+[['C%d.%d'%(i,j) for j in range(s)] for i in range(1,d+1)]
    V = list(range(2*s+e))
    L, R = sum(X,[])+V+P, sum(C,[])+Q+V+['y']
    edges = {}
    def join(U,W,val=True):
        if val is not False:
            edges.update({(u,v):val for u in U for v in W})
    for i in range(d+1):
        join(X[i],sum(C[:i+2],[]))
    join(X[d],Q)
    join(V,sum(C,[])+Q)
    join(P,R)
    U = [V[i*b*w:(i+1)*b*w] for i in range(h)]
    Z = [V[(h*w+i)*b:(h*w+i+1)*b] for i in range(h)]
    D, H = V[s:2*s-t], V[2*s-t:]
    for group in U+Z:
        join(group,group)
    join(V,D)
    join(H,V)
    if not broken:
        for i,j in product(range(h),repeat=2):
            a = A[i,j]
            join(U[i],Z[j],not a if type(a) is bool else -a)
    assert len(L)==len(R)==k*s+1+e
    def lift(I,J):
        S = sum((U[i] for i in I),[])+sum((Z[j] for j in range(h) if j not in J),[])
        F = sorted(set(V[:s])-set(S))
        M = list(zip(S+D,Q))+list(zip(P,F+H[:t]))+list(zip(H,S))+list(zip(F,D))
        M += list(zip(H[t:],H[t:]))+list(zip(sum(X[1:],[]),sum(C,[])))
        return M
    return L,R,edges,s,lift


def surplus(L,R,E,r,exhaust=False):
    # A bad set misses a column j and contains some i nonadjacent to j.
    # For each such pair minimize |N(S)|-|S| with i forced. Rows having
    # identical neighborhoods and columns with identical exclusions are twins.
    N = {i:frozenset(v for u,v in E if u==i) for i in L}
    if exhaust:
        masks = [sum(1<<j for j,v in enumerate(R) if v in N[i]) for i in L]
        best = len(R)-1
        unions = [0]
        for m in masks:
            unions.extend([x|m for x in unions])
        for a,z in enumerate(unions[1:],1):
            if z.bit_count() < len(R):
                best = min(best,z.bit_count()-a.bit_count())
        assert best==r
    best,tests = len(R)-1,0
    for W in set(frozenset(i for i in L if j not in N[i]) for j in R):
        if not W:
            continue
        D = nx.DiGraph()
        big = 3*len(L)+1
        for i in W:
            D.add_edge('s',(0,i),capacity=1)
            for v in N[i]:
                D.add_edge((0,i),(1,v),capacity=big)
                D.add_edge((1,v),'t',capacity=1)
        for i in {N[i]:i for i in W}.values():
            D['s'][0,i]['capacity']=big
            c = nx.minimum_cut_value(D,'s','t')
            best=min(best,c-len(W))
            D['s'][0,i]['capacity']=1
            tests+=1
    assert best==r,(best,r)
    return tests


def concrete():
    cuts=checks=allsets=pos=0
    for h,k,e in [(1,3,0),(1,4,0),(1,5,0),(2,3,0),(2,4,0),(1,3,1),(1,3,3),(1,4,4)]:
        for p in range(1,h+1):
            for bits in product([False,True],repeat=h*h):
                A = dict(zip(product(range(h),repeat=2),bits))
                L,R,E,s,lift = build(h,p,k,e,A)
                assert has_pm(graph(L,R,E))
                test_all = len(L)<=17
                cuts+=surplus(L,R,E,s-1,test_all)
                allsets+=test_all
                checks+=1
                for I,J in product(list(combinations(range(h),p)),repeat=2):
                    ok=all(A[i,j] for i,j in product(I,J))
                    x,y,cost=check_matching(L,R,E,lift(I,J))
                    assert (x,y,cost)==('x','y',k+int(ok)),(I,J,cost)
                    pos+=1
    print('graphs with exact surplus and PM',checks,'anchored cuts',cuts,
          'also all subsets',allsets,'direct lift costs',pos,flush=True)


def challenge(h,p,k,e,mode,solvers=('cadical195','g4')):
    m=Model()
    A={ij:m.var(('A',ij)) for ij in product(range(h),repeat=2)}
    L,R,E,s,lift=build(h,p,k,e,A,mode=='broken')
    if mode in ('no','broken','weaker'):
        for I,J in product(list(combinations(range(h),p)),repeat=2):
            m.cnf.append([-A[i,j] for i,j in product(I,J)])
    m.witness(L,R,E,k+(mode=='upper')-(mode=='weaker'))
    if k==3 and e>=3 and mode!='weaker':
        # Redundant consequences for any free pair. T,U contain the mates
        # of each respective exposed neighborhood. Use only constant edges
        # for the lower bounds. A crossing edge repairs in <=3.
        T,U={},{}
        for side,group,variables,free in [(0,L,T,m.X),(1,R,U,m.Y)]:
            for i in group:
                variables[i]=m.var(('mate',side,i))
            by_degree={}
            for i in group:
                nb={pair[1-side] for pair,z in E.items() if pair[side]==i and z is True}
                by_degree.setdefault(len(nb),[]).append(free[i])
                for pair,z in m.M.items():
                    if pair[1-side] in nb:
                        m.cnf.append([-free[i],-z,variables[pair[side]]])
            for cnt,flags in by_degree.items():
                other=[v for v in free.values() if v not in flags]
                m.cnf.extend(other+c for c in CardEnc.atleast(list(variables.values()),
                             bound=cnt,vpool=m.pool).clauses)
        for (i,j),a in E.items():
            if i in T and j in U:
                m.cnf.append([-T[i],-U[j]]+([] if a is True else [-a]))
    if mode=='wrong':
        m.cnf.append([-m.X['x'],-m.Y['y']])
    m.solve(str((h,p,k,e,mode)),mode in ('yes','weaker','broken'),solvers,mode=='broken')
    if mode=='broken':
        print(' broken omitted all implications, A=',[int(z in m.values) for z in A.values()])


if __name__=='__main__':
    concrete()
    print('h,p,k,e,mode vars clauses solvers result')
    for mode in ['yes','no','weaker','wrong','upper','broken']:
        challenge(1,1,3,0,mode)
    for case in [(1,1,4,0),(1,1,3,1),(2,1,3,0),(2,2,3,0),(1,1,3,3)]:
        for mode in ['yes','wrong','no']:
            challenge(*case,mode)
