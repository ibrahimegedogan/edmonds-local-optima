"""Structural falsification. Distinguish finite exhaustion, model and budget.
These are graph synthesis or reduced-count tests, not the decision CNFs."""
from crosscheck import *
from sat import CardEnc,IDPool
from itertools import combinations, product
from structure import ge, without
from examples import flexible
from time import perf_counter

class Theory:
    def __init__(self):
        self.I=IDPool()
        self.s=Cadical195()
    def card(self,vals,b,kind='equals'):
        self.s.append_formula(getattr(CardEnc,kind)(list(vals),bound=b,vpool=self.I).clauses)
    def clause(self,*vals):
        self.s.add_clause(list(vals))
    def finish(self,name):
        assert self.s.solve() is False,name
        self.s.delete()
        print(name,'UNSAT')

def projection(b,d,mode):
    # r high rows + s high columns = b+d+1. Chosen real links
    # need distinct rows, and all but two need distinct columns.
    t=Theory()
    m=b+d
    R=[t.I.id(('r',i)) for i in range(m)]
    C=[t.I.id(('c',i)) for i in range(m)]
    for group in (R,C):
        for a,z in zip(group,group[1:]):t.clause(a,-z)  # count symmetry
    t.card(R+C,m+1)
    if mode=='triple':
        # no lost rows. Even a triple consumes at least m-2 columns.
        t.card(R,b,'atleast')
        t.card(C,b-2,'atleast')
    elif mode=='internal':
        t.card(R,b-2,'atleast')
        t.card(C,b-2,'atleast')
    elif mode=='two-required':
        # Two distinct required pairs and arbitrary other incidence
        links=[t.I.id(('link',i)) for i in range(b)]
        holes=[t.I.id(('hole',i)) for i in range(b)]
        t.card(links+holes,b-4,'atmost')
        t.card(links,b-2,'atleast')
    t.finish('project '+str((b,d,mode)))

def kernel():
    t=Theory()
    xs=[]
    # Try even 97 surviving *other* holes. Allow each type one over capacity.
    for mask in range(16):
        k=mask.bit_count()+2
        block=[t.I.id((mask,j)) for j in range(k+1)]
        t.card(block,k,'atmost')
        xs.extend(block)
    # total slots is only 80, so pad with explicitly false variables.
    for i in range(20):
        z=t.I.id(('pad',i))
        xs.append(z)
        t.clause(-z)
    t.card(xs,97,'atleast')
    t.finish('kernel97')

def synth(mode,n,h=1,budget=120):
    # Fixed diagonal PM, one augmenting path, h shared edges (h=0,1).
    # The cone mode uses 2n-1 real vertices and an unpaid apex.
    t=Theory()
    v=set(range(2*n))
    E=sorted(combinations(sorted(v),2))
    X={e:t.I.id(e) for e in E}
    def require_pm(key,force=None,shore=None):
        z={e:t.I.id((key,e)) for e in E}
        for e in E:t.clause(-z[e],X[e])
        for x in v:t.card((z[e] for e in E if x in e),1)
        if force is not None:t.clause(z[force])
        if shore is not None:t.card((z[e] for e in E if len(shore.intersection(e))==1),3,'atleast')
        return z
    if mode=='cone':
        a=2*n-1
        W={(i,i+1) for i in range(0,2*n-4,2)}
        for i in range(a):require_pm(('del',i),(i,a))
    else:
        W={(i,i+1) for i in range(1,2*(n-h)-1,2)}|{(i,i+1) for i in range(2*(n-h),2*n,2)}
        for i in range(0,2*n,2):t.clause(X[i,i+1])
        if mode=='degree':
            Z=[require_pm(('fan',j)) for j in range(5)]
            for y in range(1,2*n):t.card([z[0,y] for z in Z],1,'atmost')
        if mode=='slice':
            for k in range(1,len(W)):
                for I in combinations(sorted(W),k):
                    require_pm(('split',I),shore=nodes(I)|{0})
    for e in W:t.clause(X[e])
    if n<=8:
        # Eager full obstruction list in the small orders.
        def forbid(rem,lits):
            if not rem:
                t.s.add_clause(lits)
                return
            x=min(rem)
            for y in rem-{x}:forbid(rem-{x,y},lits+[-X[x,y]])
        for I in combinations(sorted(W),h+1):
            forbid(v-nodes(I),[])
    rounds=0
    status='LIMIT'
    # Each learned clause forbids the edge set of a real violating PM.
    while rounds<budget:
        t.s.conf_budget(300000 if n<=8 else 25000)
        value=t.s.solve_limited()
        if value==False:
            status='UNSAT'
            break
        if value is None:break
        pos=set(t.s.get_model())
        G=nx.Graph()
        G.add_nodes_from(v)
        G.add_edges_from(e for e in E if X[e] in pos)
        F=mm(G,lambda e:int(e in W))
        assert 2*len(F)==len(G)
        if len(F&W)<=(0 if h==0 and mode!='cone' else 1):
            # The synthesis drops connectedness. Check that independently.
            A=nx.Graph()
            A.add_nodes_from(G)
            A.add_edges_from(e for e in G.edges if len(mm(without(G,e)))==n-1)
            if nx.is_connected(A):
                raise AssertionError((mode,n,sorted(G.edges),sorted(W)))
            # Necessary connectivity clause. Only used if the relaxation succeeds.
            S=set(nx.node_connected_component(A,0))
            cross=[e for e in E if len(S.intersection(e))==1]
            z=require_pm(('connect',rounds))
            t.clause(*(z[e] for e in cross))
        else:
            t.clause(*[-X[e] for e in F])
        rounds+=1
    t.s.delete()
    print(mode,n,h,status,rounds)

def concrete():
    g=nx.complete_graph(6)
    g.remove_edge(0,5)
    assert maximum_score(g,{(1,2),(3,4)})==1 and g.degree(0)==4
    assert all(len(mm(without(g,e)))==2 for e in g.edges)
    print('degree 4 attained on K6-e')
    for k in [4,5]:
        g=port(k)
        w={(i,i+k) for i in range(k-2)}|{(k-2,2*k),(k-1,2*k+1)}
        assert len(w)==len(mm(g))-1 and maximum_score(g,w)==1
        assert not two(g) and double(g) and poly(g)
        print('counterexample',k,sorted(map(lambda e:edge(*e),g.edges)),'W',sorted(w))
    for group,l,g in cases():
        if group=='probe' and l in ['46','47','48']:
            w={(0,12),(1,15),(2,14),(3,5),(4,6),(7,8),(9,10)}
            assert len(w)==len(mm(g))-1 and all(g.has_edge(*e) for e in w)
            assert maximum_score(g,w)==1 and not two(g) and double(g) and poly(g)
            print('probe',l,sorted(edge(*e) for e in g.edges),'W',sorted(w))
    # Strictly larger examples with multi-component deletion at both holes
    for a in (6,10,14,20):
        g=flexible(a)
        w={(i,i+1) for i in range(1,2*a-1,2)}|{(2*a,2*a+1)}
        assert maximum_score(g,w)==1
        for x in (0,2*a-1):
            D,B,C=ge(without(g,[x]))
            assert len(D)>1 and g.degree(x)<=4
        print('multi',a,'holes',0,2*a-1,'degree',g.degree(0),g.degree(2*a-1))

def main():
    assert __debug__
    concrete()
    kernel()
    for b in (6,7,10):
        for mode in ('internal','triple','two-required'):projection(b,0,mode)
    for d in (1,2,9,96):
        for mode in ('internal','triple'):projection(d+6,d,mode)
    for mode in ('slice','degree'):
        for n in (7,8):
            for h in (0,1):synth(mode,n,h,300)
    synth('cone',7,1,200)
    # Independent CNF feasibility of the cone counting inequality at order 25.
    # One possible tight 3-shore was removed. Even giving every remaining
    # nested separating shore the full half-unit cannot pay for the W edges.
    t=Theory()
    paid=[t.I.id(('paid',i)) for i in range(2*(12-2))]
    for x in paid:t.clause(x)
    t.card(paid,4+12-2,'atmost')
    t.finish('cone25-count')
    synth('cone',13,1,200)
    print('PASS')

if __name__=='__main__':
    with open('audit.log','w',buffering=1) as f:
        sys.stdout=f
        main()
        sys.stdout=sys.__stdout__
