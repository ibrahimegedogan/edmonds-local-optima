"""Additional regression tests, including many successive exact crossing states."""
from adversarial import tower
from compare import *

def lifted(c):
    length=c+1
    n=length+c
    g=nx.Graph((2*i,2*i+1) for i in range(n))
    g.add_edges_from((2*i,2*i+3) for i in range(length-1))
    g.add_edges_from((0,2*i+1) for i in range(length,n))
    b=nx.disjoint_union(g,nx.complete_graph(2))
    joins=b.copy()
    joins.add_edge(2*length-2,2*n+1)
    return g,b,joins

def main():
    for p in [1,3,5]:
        g,W=tower(p,2)
        for engine in [Cadical195,Glucose4]:
            a,x=unrestricted(g,2,engine,p)
            assert a
            print('local',p,engine.__name__,a,x)
    g=nx.Graph()
    g.add_edges_from((i,j+5) for i,a in enumerate([0,1,1,2,2])
                     for j,b in enumerate([0,0,1,1,2]) if a>=b)
    assert maximum_score(g,{(i,i+4) for i in range(1,5)})==2
    triplecheck('hole-class',g,3,expected=True)
    for c in [3,4]:
        for i,g in enumerate(lifted(c)):
            assert nx.is_forest(g)
            triplecheck('lift-variant-'+str(i),g,c+int(i>0),expected=i==2)
    for k in [4,8,14]:
        g,W=strip(k)
        s=Counter()
        assert poly.chain(g,poly.pairs(g),set(g)-nodes(W),2,set(),0,s,width=12,step=5)
        assert s['states']>=k and s['multi']>=k
        print('long-vector',k,dict(s))
    print('PASS')

if __name__=='__main__':
    assert __debug__
    with (HERE/'extensions.log').open('w',buffering=1) as sys.stdout:main()
