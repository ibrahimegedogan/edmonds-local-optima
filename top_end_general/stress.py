"""Adversarial compositions and independent unrestricted c=2 SAT separation."""
from crosscheck import *
from sat import CardEnc, IDPool
from examples import flexible
from structure import ge, without, cap_twins
from random import Random
from itertools import combinations
from math import prod

def lazy(g,engine):
    n=len(mm(g))
    p=IDPool()
    E={edge(a,b):p.id(edge(a,b)) for a,b in g.edges}
    holes={x:p.id(x) for x in g}
    clauses=[]
    for x in g:
        clauses+=CardEnc.equals([holes[x]]+[E[edge(x,y)] for y in g[x]],bound=1,vpool=p).clauses
    clauses+=CardEnc.equals(list(holes.values()),bound=len(g)-2*n+2,vpool=p).clauses
    full=g.number_of_edges()==len(g)*(len(g)-1)//2
    stars=all(sum(g.degree(x)>1 for x in S)<=1 for S in nx.connected_components(g))
    if full or stars:  # every disjoint pair extends, and incident edges already conflict
        clauses+=CardEnc.atmost(list(E.values()),bound=1,vpool=p).clauses
    else:
        # Eagerly separate a subset for a lower bound on rejections.
        for F in (mm(g),):
            clauses+=CardEnc.atmost([E[e] for e in F],bound=1,vpool=p).clauses
    with engine(bootstrap_with=clauses) as solver:
        rounds=0
        while solver.solve():
            rounds+=1
            model=set(solver.get_model())
            W={e for e,x in E.items() if x in model}
            assert len(W)==n-1 and len(nodes(W))==2*len(W)
            F=mm(g,lambda e:int(e in W))
            if len(F&W)<=1:return True,rounds
            for a,b in combinations(F,2):solver.add_clause([-E[a],-E[b]])
    return False,rounds

def mix(t,length,leaves,mode):
    g=flexible(t)
    u,v=0,2*t-1
    # Subdivided end with a two-port odd-ear pocket, and a star at the other end.
    m=len(g)
    g.add_edges_from((m+i,m+i+1) for i in range(2*length-1))
    g.add_edges_from([(u,m),(2,m+2*length-1)])
    b=len(g)
    g.add_edges_from((b,b+i+1) for i in range(leaves))
    g.add_edge(v,b)
    if mode==1:g.add_edge(2*t+1,b)
    if mode==2:g.add_edge(1,m+2*length-1)
    if mode==3:g.add_edges_from([(u,b),(v,m)])
    if mode==4:g.add_edges_from([(u,m+2*length),(2,m),(v,m+1),(b,3)])
    if mode==5:
        z=len(g)
        g.add_edges_from([(u,z),(2,z+1),(z,z+1)])
    return g

def corpus():
    for t in [5,6,7,9,12]:
        for mode in range(6):
            yield f'mix-{t}-{mode}',mix(t,1+(mode+t)%3,2+mode%3,mode)
    rng=Random(591438)
    for i in range(50):
        g=mix(5+i%3,1,2,i%2)
        for j in range(1+i%5):
            g.add_edge(*rng.sample(range(len(g)),2))
        yield 'mut-'+str(i),g
    for b in range(4,8):
        for q in (1,2):
            g=port(b)
            if q==2:
                g.add_edge(2*b+2,2*b+3)
                g.add_edges_from((x,y) for x in range(b) for y in [2*b+2,2*b+3])
            yield f'ports-{b}-{q}',g
    for n in (23,25,27):
        yield 'cycle-'+str(n),nx.cycle_graph(n)
    for b in (5,6,7):
        yield 'rows-'+str(b),nx.complete_bipartite_graph(b,b+1)
    # More than 96 surviving holes after the twin cap
    g=nx.Graph()
    for j in range(52):
        g.add_edges_from((j,j+52+52*k) for k in range(3))
    assert len(cap_twins(g,1))-2*len(mm(g))==104
    yield 'def104',g
    for n in (20,32,42):
        yield 'complete-'+str(n),nx.complete_graph(n)

def main():
    assert __debug__
    count=Counter()
    for l,g in corpus():
        s=Counter()
        # Dense cliques are certified directly, no enumerator is invoked.
        a,qa=lazy(g,Cadical195)
        b,qb=lazy(g,Glucose4)
        ans=poly(g,s)
        assert a==b==ans,(l,a,b,ans,sorted(g.edges))
        if not l.startswith('complete'):
            assert two_fixed(g)==a,l
            if two(g)!=a:print('legacy discrepancy',l,sorted(g.edges));count['legacy']+=1
            count['enumerator']+=1
        else:
            print('PM count',len(g),prod(range(1,len(g),2)))
        if l.startswith('mix') and l.endswith(('-0','-1')):assert a,l
        if l.startswith('mix'):
            t=int(l.split('-')[1])
            if l.endswith(('-0','-1')):
                H=flexible(t)
                assert len(ge(without(H,[0]))[0])>1
                assert len(g)>2*len(mm(g))
        count['chain']+=s['chain']
        count['yes']+=a
        count['graphs']+=1
        print(l,len(g),len(g)-2*len(mm(g)),int(a),qa,qb,s['pockets'],s['cuts'])
    print('summary',dict(sorted(count.items())))
    assert count['chain']>0
    print('PASS')

if __name__=='__main__':
    with open('stress.log','w',buffering=1) as f:
        sys.stdout=f
        main()
        sys.stdout=sys.__stdout__
