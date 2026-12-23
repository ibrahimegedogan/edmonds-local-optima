"""Exercise the decomposition with the optional fast search disabled."""
from compare import *

def tower(p,h):
    g=nx.Graph()
    W=set()
    last=[]
    for i in range(p):
        A=[i]
        for j in range(h):
            x=p+2*(i*h+j)
            B=[x,x+1]
            g.add_edge(*B)
            g.add_edges_from(product(A,B))
            W.add(tuple(B))
            A=B
        last.extend(A)
    g.add_edges_from(combinations(last,2))
    return g,W

def bridge(t,count):
    g=nx.disjoint_union_all([flexible(t) for _ in range(count)])
    for j in range(count-1):
        g.add_edge((2*t+2)*j+2*t-1,(2*t+2)*(j+1))
    return g

def nested(t):
    g=nx.complete_bipartite_graph(5,5)
    g.remove_edges_from(product([3,4],[8,9]))
    g=nx.disjoint_union(g,flexible(t))
    # Two independent active components. Keep just two rows as ports.
    g.add_edges_from(product([3,4],range(10,len(g))))
    return g

def direct(g,parts,holes,c):
    V=set(g)
    n=len(mm(g))
    A={e for e in poly.pairs(g) if len(mm(without(g,e)))==n-1}
    stats=Counter()
    big=[frozenset(R) for R in parts]
    yes=poly.combine(g,A,poly.pairs(g)-A,big,dict.fromkeys(big,1),frozenset(),set(holes),stats,{})
    print('direct',len(g),len(big),yes,dict(stats))
    assert yes and stats['chains']>=c-1

def extra():
    for p,h in [(1,2),(3,1),(3,2),(5,2),(3,3)]:
        g,W=tower(p,h)
        assert all(poly.pm(without(g,[x])) for x in g)
        assert maximum_score(g,W)==h and len(g)==p*(2*h+1)
        print('tower',p,h,len(g),sorted(W))
        if len(mm(g))>=h+1:
            triplecheck(f'tower-{p}-{h}',g,h+1,expected=True if p==3 else None)
    for i in (2,3):
        t=5
        s=2*t+2
        g=bridge(t,i)
        triplecheck('bridge-'+str(i),g,i+1,expected=True)
        direct(g,[range(j*s,(j+1)*s) for j in range(i)],[0,i*s-3],i+1)
        triplecheck('bridge-low-'+str(i),g,i,expected=False)
    for t in [4,8]:
        g=nested(t)
        triplecheck('nested-'+str(t),g,3,expected=True)
        direct(g,[range(10),range(10,len(g))],[8,9],3)
    for g,W in [ports(True),ports(),degree()]:
        # Direct call on the promised active component, including obligatory pocket reward.
        n=len(mm(g))
        A={e for e in poly.pairs(g) if len(mm(without(g,e)))==n-1}
        J=frozenset(range(min(len(g),16)))
        s=Counter()
        assert poly.combine(g,A,poly.pairs(g)-A,[J],{J:2},frozenset(),set(g)-nodes(W),s,{})
        print('sharp-plan',len(g),dict(s))
    for label,g,W in list(saved())[1:]:
        # Force genuine bounded multi-crossing transitions at smaller sizes.
        s=Counter()
        H=poly.pairs(g)
        assert poly.chain(g,H,set(g)-nodes(W),2,set(),0,s,width=20,step=len(g)-3)
        assert s['multi'] and s['states']
        print('vector',label,dict(s))
        assert not poly.chain(g,H,set(g)-nodes(W),1,set(),0,s,width=20,step=len(g)-3)
        print('vector-no',label,dict(s))
    for line in (HERE/'planar.log').read_text().splitlines():
        if line.startswith('FOUND'):
            n=int(line.split()[1])
            g=nx.Graph(ast.literal_eval(line[line.index('['):]))
            assert nx.check_planarity(g)[0] and maximum_score(g,normal(n,2))==2
            triplecheck('planar-'+str(n),g,3,expected=True)
    for name,g in list(seeded())[:35]:
        n=len(mm(g))
        if n>=4 and len(g)<=13:
            triplecheck('forced-'+name,g,3,force=True)
    for label,g,W in saved():
        triplecheck('forced-'+label,g,3,force=True)
    # Regression on sparse deficient and multi-component cases with random contacts.
    rng=Random(903281)
    for i in range(32):
        g=nx.disjoint_union(nx.cycle_graph(5),nx.path_graph(5+i%4))
        for _ in range(i%6):g.add_edge(*rng.sample(range(len(g)),2))
        triplecheck('odd-mix-'+str(i),g,3,force=True)
    print('PASS')

if __name__=='__main__':
    assert __debug__
    with (HERE/'adversarial.log').open('w',buffering=1) as sys.stdout:extra()
