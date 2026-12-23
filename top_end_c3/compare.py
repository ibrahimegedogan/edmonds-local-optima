"""Independent unrestricted SAT searches, alternating-path oracle and comparisons."""
from common import *
from families import strip, ports, degree
import poly
from verify import matchings, cost
from sat import cases
from examples import flexible, seeded
from random import Random
import platform, pysat

def unrestricted(g,h,engine,missing=None):
    n=len(mm(g))
    P=IDPool()
    E={e:P.id(e) for e in sorted(poly.pairs(g))}
    holes={x:P.id(x) for x in g}
    cnf=[]
    for x in g:
        cnf.extend(CardEnc.equals([holes[x]]+[E[edge(x,y)] for y in g[x]],1,vpool=P).clauses)
    if missing is None:missing=len(g)-2*n+2
    cnf.extend(CardEnc.equals(list(holes.values()),missing,vpool=P).clauses)
    if all(len(g.subgraph(C).edges)==len(C)*(len(C)-1)//2 for C in nx.connected_components(g)):
        cnf.extend(CardEnc.atmost(list(E.values()),h,vpool=P).clauses)
    def separate(s,F):
        s.append_formula(CardEnc.atmost([E[e] for e in sorted(F)],h,vpool=P).clauses)
    with engine(bootstrap_with=cnf) as s:
        iterations=0
        # Seed with diverse actual maximum matchings.
        freq=Counter()
        for _ in range(min(len(E),12)):
            F=mm(g,lambda e:-freq[e])
            if all(freq[e] for e in F):break
            freq.update(F)
            separate(s,F)
        while s.solve():
            iterations+=1
            pos=set(s.get_model())
            W={e for e,v in E.items() if v in pos}
            assert 2*len(W)==len(g)-missing and len(nodes(W))==2*len(W)
            F=mm(g,lambda e:int(e in W))
            if len(W&F)<=h:return True,iterations
            separate(s,F)
        return False,iterations

def triplecheck(name,g,c,force=False,expected=None):
    s=Counter()
    a,x=unrestricted(g,c-1,Cadical195)
    b,y=unrestricted(g,c-1,Glucose4)
    assert a==b and (expected is None or a==expected),(name,a,b,expected)
    z=poly.drop(g,c,s,shortcut=not force)
    assert a==z,(name,a,z,sorted(g.edges))
    print('case',name,len(g),len(g.edges),len(mm(g)),c,int(a),x,y,dict(s))
    return int(a)

def atlas():
    totals=Counter()
    stats=Counter()
    for g in nx.graph_atlas_g():
        totals['graphs']+=1
        table=[(len(W),cost(g,W)) for W in matchings(g,set(g))]
        totals['matchings']+=len(table)
        n=max(k for k,d in table)
        for c in range(1,n+1):
            exact=min(k for k,d in table if d>n-c)
            assert poly.beta(g,c,stats)==exact
            assert poly.drop(g,c,stats,shortcut=False)==(exact<n)
            totals['tests']+=1
    for name,g in list(seeded())[:24]:
        n=len(mm(g))
        oracle=[(len(W),cost(g,W)) for W in matchings(g,set(g))]
        for c in range(1,n+1):
            exact=min(k for k,d in oracle if d>n-c)
            assert poly.beta(g,c,stats)==exact
            totals['extra']+=1
    print('atlas',dict(totals),dict(stats))

def baseline():
    totals=Counter()
    for group,label,g in cases():
        n=len(mm(g))
        if n>=3:
            totals['yes']+=triplecheck(group+'-'+label,g,3)
            totals[group]+=1
        else:print('outside domain',group,label,n)
    for label,g,W in saved():
        for c in (2,3,4):
            totals['brick']+=1
            totals['yes']+=triplecheck(label,g,c,expected=c>=int(label[-1])+1)
    print('baseline',dict(totals))

def large():
    for k in [1,2,3,4,5,6,7,8,10,15,20]:
        g,W=strip(k)
        triplecheck('strip-'+str(k),g,3,expected=True)
        if k in (1,4,8,15):
            triplecheck('stripNO-'+str(k),g,2,expected=False)
        if k in (4,6,10):
            triplecheck('lift-'+str(k),nx.disjoint_union(g,nx.complete_graph(2)),4,expected=True)
    for g,W in [ports(),ports(True),degree()]:
        triplecheck('sharp-'+str(len(g)),g,3,expected=True)
    for k in [10,16,25]:
        g=nx.disjoint_union(nx.ladder_graph(k),nx.complete_graph(6))
        g.add_edge(0,2*k)
        triplecheck('ladder-clique-'+str(k),g,3,expected=False)
        triplecheck('covered-'+str(k),flexible(k),3,expected=True)
    for j in (3,6,9):
        triplecheck('wheel-'+str(j),nx.wheel_graph(4*j+2),3,expected=False)
    for c in (3,4,5):
        for n in (9,12):
            triplecheck('odd-'+str(n),nx.cycle_graph(2*n+1),c)
    for k in (4,7):
        g=strip(k)[0]
        g.remove_node(0)
        triplecheck('minus-'+str(k),g,3)
        triplecheck('deficient-'+str(k),nx.disjoint_union(strip(k)[0],nx.empty_graph(3)),3,expected=True)
    for line in (HERE/'planar.log').read_text().splitlines() if (HERE/'planar.log').exists() else []:
        if line.startswith('FOUND'):
            g=nx.Graph(ast.literal_eval(line[line.index('['):]))
            triplecheck('planar-'+str(len(g)),g,3,expected=True)

if __name__=='__main__':
    assert __debug__
    name=sys.argv[1]
    with (HERE/(name+'.log')).open('w',buffering=1) as sys.stdout:
        print('versions',platform.python_version(),nx.__version__,pysat.__version__)
        {'atlas':atlas,'baseline':baseline,'large':large}[name]()
        print('PASS')
