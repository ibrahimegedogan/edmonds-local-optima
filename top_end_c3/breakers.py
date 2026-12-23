"""Adversarial synthesis and separate projected SAT experiments."""
from common import *
from itertools import permutations

def direct_assignment(a,missing,engine):
    """Graph variables and strict Hall certificates. No potential assumptions."""
    V=range(a)
    P=IDPool()
    X={(i,j):P.id(('edge',i,j)) for i,j in product(V,repeat=2)}
    t=a-missing
    cnf=[[X[i,i]] for i in range(t)]
    # Permuting the marked pairs together preserves every condition.
    # Sort their incidences with the missing rows and columns lexicographically.
    def word(i):
        return [X[i,j] for j in range(t,a)]+[X[j,i] for j in range(t,a)]
    for i in range(t-1):
        A,B=word(i),word(i+1)
        for k in range(len(A)):
            for v in product((-1,1),repeat=k):
                cnf.append([x*b for x,b in zip(A,v)]+[x*b for x,b in zip(B,v)]+[-A[k],B[k]])
    for side in (0,1):
        for S in (tuple(range(t,a)),):
            for count in range(1,missing+1):
                for T in combinations(S,count):
                    Y=[]
                    for j in V:
                        y=P.id(('surplus',side,T,j))
                        Y.append(y)
                        cnf.append([-y]+[X[(i,j) if side==0 else (j,i)] for i in T])
                    cnf+=CardEnc.atleast(Y,count+1,vpool=P).clauses
    for x,y in product(V,repeat=2):
        M={(i,j):P.id((x,y,i,j)) for i,j in X if i!=x and j!=y}
        for e in M:cnf.append([-M[e],X[e]])
        for side,z in enumerate((x,y)):
            for i in V:
                if i!=z:cnf+=CardEnc.equals([v for e,v in M.items() if e[side]==i],1,vpool=P).clauses
    # Every triple requires a Hall obstruction in its residual square.
    for triple in combinations(range(t),3):
        U=sorted(set(V)-set(triple))
        L={i:P.id(('L',triple,i)) for i in U}
        R={j:P.id(('R',triple,j)) for j in U}
        cnf+=CardEnc.atleast(list(L.values())+list(R.values()),len(U)+1,vpool=P).clauses
        cnf.extend([-L[i],-R[j],-X[i,j]] for i,j in product(U,repeat=2))
        # Small fixed orders only. Dual and primal obstructions aid propagation.
        cnf.extend([-X[i,j] for i,j in zip(U,perm) if i!=j or i>=t] for perm in permutations(U))
    # Independently check any satisfying graph for a violating permutation.
    def violate(adj,i,used,marks,prefix):
        if marks+max(0,t-i)<3:return
        if i==a:
            yield prefix
            return
        for j in adj[i]:
            if j not in used:
                yield from violate(adj,i+1,used|{j},marks+int(i==j and i<t),
                                   prefix if i==j and i<t else prefix+[-X[i,j]])
    with engine(bootstrap_with=cnf) as s:
        if not s.solve():return 'UNSAT'
        model=set(s.get_model())
        adj=[[j for j in V if X[i,j] in model] for i in V]
        assert next(violate(adj,0,set(),0,[]),None) is None
        g=nx.Graph((i,a+j) for i in V for j in adj[i])
        if missing==2:g.add_edge(t,t+1)
        from compare import unrestricted
        assert all(unrestricted(g,2,S)[0] for S in (Cadical195,Glucose4))
        return 'SAT'

def synth(V,W,exits,h,engine,limit):
    # Exterior graph after removing a hole (degree test) or entire odd Q (cone).
    # For each requested exit require a perfect completion after deleting it.
    P=IDPool()
    X={e:P.id(e) for e in combinations(V,2)}
    cnf=[[X[e]] for e in W]
    for u in exits:
        D={e:P.id((u,e)) for e in X if u not in e}
        for e in D:cnf.append([-D[e],X[e]])
        for x in V:
            if x!=u:cnf.extend(CardEnc.equals([D[e] for e in D if x in e],1,vpool=P).clauses)
    with engine(bootstrap_with=cnf) as s:
        for step in range(limit):
            if not s.solve():return 'UNSAT',step
            pos=set(s.get_model())
            g=nx.Graph()
            g.add_nodes_from(V)
            g.add_edges_from(e for e,v in X.items() if v in pos)
            ok=True
            for u in exits:
                L=without(g,[u])
                F=mm(L,lambda e:int(e in W))
                if len(F&W)>h:
                    ok=False
                    s.add_clause([-X[e] for e in F-W])
            if ok:return 'SAT',step
        return 'LIMIT',limit

def assign(a,missing,engine):
    # Relax to normalized integral potentials. No edges outside the partial diagonal
    # need to be forced for this projected impossibility test.
    P=IDPool()
    cnf=[]
    def vector(name,size):
        X=[P.id((name,i)) for i in range(size)]
        cnf.extend([-b,x] for x,b in zip(X,X[1:]))
        return X
    # p in [0,2], q+2 in [0,3].
    rows=[vector(('r',i),2) for i in range(a)]
    cols=[vector(('c',i),3) for i in range(a)]
    for i in range(a-missing):
        cnf+=CardEnc.atleast(rows[i]+cols[i],3,vpool=P).clauses
    cnf+=CardEnc.atmost(sum(rows+cols,[]),2*a+2,vpool=P).clauses
    with engine(bootstrap_with=cnf) as s:return s.solve()

def planar_window(engine,ban):
    # 13 successive two-vertex layers in a long good interval.
    # Bit 0 denotes the low endpoint, bit 1 the high.
    P=IDPool()
    n=13
    I=range(n)
    R=range(-1,2)
    X={(i,a):P.id(('type',i,a)) for i in I for a in R}
    E={((i,x),(j,y)):P.id(('edge',i,x,j,y)) for i,j in combinations(I,2)
       if j-i<=3 for x,y in product((0,1),repeat=2)}
    cnf=[]
    for i in I:cnf+=CardEnc.equals([X[i,a] for a in R],1,vpool=P).clauses
    for ((i,x),(j,y)),q in E.items():
        for a,b in product(R,repeat=2):
            if (2-a if x else a)+(2-b if y else b)<2*(j-i):
                cnf.append([-q,-X[i,a],-X[j,b]])
    for i in range(3,n-3):
        for x in (0,1):
            cnf+=CardEnc.atleast([q for e,q in E.items() if (i,x) in e],2,vpool=P).clauses
        cnf.append([q for ((a,x),(b,y)),q in E.items() if a<i<b])
        cnf.append([q for ((a,x),(b,y)),q in E.items() if a<=i<b and
                    (a,x)!=(i,1) and (b,y)!=(i+1,1)])
    if ban:
        for i in range(n-4):
            # Two long links and six off-diagonal legs, the other three legs
            # are W edges. Suppressing the two end highs gives K3,3.
            legs=[((j,0),(j+1,1)) for j in (i+1,i+2,i+3)]
            legs+=[((j-1,1),(j,0)) for j in (i+1,i+2,i+3)]
            legs+=[((j,1),(j+3,1)) for j in (i,i+1)]
            cnf.append([-E[e] for e in legs])
    with engine(bootstrap_with=cnf) as s:return s.solve()

def projected(engine):
    def check(label,units,total,required,expected):
        P=IDPool()
        cnf=[]
        X=[]
        for i,(size,cap) in enumerate(units):
            Y=[P.id((i,j)) for j in range(size)]
            cnf+=CardEnc.atmost(Y,cap,vpool=P).clauses
            X+=Y
        if total is not None:cnf+=CardEnc.atmost(X,total,vpool=P).clauses
        cnf+=CardEnc.atleast(X,required,vpool=P).clauses
        with engine(bootstrap_with=cnf) as s:result=s.solve()
        assert result==expected
        print('project',engine.__name__,label,'SAT' if result else 'UNSAT')
    for p in (1,3,5):
        # h + (p-1)y_apex, in half-units. Allow independent copies of y_apex.
        check('cone'+str(p),[(6,4)]*p,None,4*p+2,False)
    # Two slots per final cost for h+1 costs, allowing surplus slots for the SAT test.
    check('degree',[(4,2)]*3,None,7,False)
    check('defect',[(1,1)]*15,6,7,False)
    # Low point edge can span at most 2h between two low points (twice units).
    check('span',[(6,4)]*2,None,9,False)
    # B outside the large column: eight rows and <=7 other size <=3 columns.
    check('small-side',[(9,8)]+[(4,3)]*7,None,30,False)
    # Derive the region bounds with the independently relaxed charges in the report.
    h=2
    B=(3*h+2)*(2*h+2)
    L=20*(B+2)*(h+1)
    # Vertices charged to W incidences, holes, and pruned labels.
    charges=[2*h,4*h,8*h,4*B*h,2*B*h,12*h,2,2*B]
    upper=sum(charges)
    assert upper<L
    check('density',[(x+1,x) for x in charges],None,upper+1,False)
    # Two selected row pairs at a=8 leave at most four row contacts
    # plus two holes to serve eight odd columns.
    check('contacts',[(8,4),(8,2)],None,8,False)
    # The matching bound on interfaces is a product count, not a SAT assumption about PMs.
    assert (2*(h+1))**2==36 and L**2+72==9000072
    print('arithmetic',engine.__name__,'B',B,'L',L,'upper',upper,'interface',L**2+72)

def main():
    for engine in (Cadical195,Glucose4):
        for missing in [1,2]:
            for a in [3*missing+2,3*missing+3]:
                yes=assign(a,missing,engine)
                print('assignment',engine.__name__,missing,a,'SAT' if yes else 'UNSAT')
                assert yes==(a==3*missing+2)
        for ban in [False,True]:
            yes=planar_window(engine,ban)
            print('window',engine.__name__,ban,'SAT' if yes else 'UNSAT')
            assert yes!=ban
        projected(engine)
        for a,k in ((5,1),(6,1),(8,2),(9,2)):
            status=direct_assignment(a,k,engine)
            print('class-graph',engine.__name__,a,k,status)
            assert (status=='SAT')==(a==3*k+2)
        for m in [4,5,6]:
            W={(i,i+1) for i in range(0,2*m,2)}
            for a in range(4):
                singles=7-2*a
                if a+singles>m:continue
                exits=list(range(2*a))+[2*(a+i) for i in range(singles)]
                status,steps=synth(range(2*m+1),W,exits,2,engine,220)
                print('degree-search',engine.__name__,m,a,status,steps)
                assert status!='SAT'
        for p in [1,3,5]:
            m=2*p+1
            W={(i,i+1) for i in range(0,2*m,2)}
            V=range(2*m+p)
            status,steps=synth(V,W,V,2,engine,40)
            print('cone-search',engine.__name__,p,len(V),status,steps)
            assert status!='SAT'
    print('PASS')
if __name__=='__main__':
    assert __debug__
    with (HERE/'breakers.log').open('w',buffering=1) as sys.stdout:main()
