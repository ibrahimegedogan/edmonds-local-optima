"""Exact finite diagnostics for the three archived witnesses."""
from common import *
from verify import isbrick

def pfaffian(g,Fs):
    # Reverse upper triangle signs. Include a variable for the common term sign.
    E={e:i+1 for i,e in enumerate(sorted(edge(*e) for e in g.edges))}
    piv={}
    for j,F in enumerate(Fs):
        inv=sum(a<c<b<d for a,b in F for c,d in F)%2
        r=sum(1<<E[e] for e in F)+1
        proof=1<<j
        while r:
            k=r.bit_length()
            if k not in piv:
                piv[k]=(r,inv,proof)
                break
            p,v,w=piv[k]
            r^=p
            inv^=v
            proof^=w
        if not r and inv:
            return False,[i for i in range(len(Fs)) if proof>>i&1]
    X=0
    for k,(r,v,_) in sorted(piv.items()):
        if (r&X).bit_count()%2!=v:X+=1<<(k-1)
    assert all((r&X).bit_count()%2==v for r,v,_ in piv.values())
    return True,[e for e in E if X>>E[e]&1]

def minor(g,T,engine):
    # A model of a cubic graph can be trimmed to a subdivision.
    # Internal path vertices have even degree, branches degree one per incident path.
    P=IDPool()
    clauses=[]
    def one(xs,k=1):
        return CardEnc.equals(xs,bound=k,vpool=P).clauses
    def atmost(xs):
        return CardEnc.atmost(xs,bound=1,vpool=P).clauses
    v=list(g)
    E=list(T.edges)
    B={(i,x):P.id(('B',i,x)) for i in T for x in v}
    A={(e,x):P.id(('A',e,x)) for e in E for x in v}
    D={(e,edge(x,y)):P.id(('D',e,edge(x,y))) for e in E for x,y in g.edges}
    for i in T:clauses.extend(one([B[i,x] for x in v]))
    for x in v:
        clauses.extend(atmost([B[i,x] for i in T]+[A[e,x] for e in E]))
        for e in E:
            ids=[D[e,edge(x,y)] for y in g[x]]
            for d in ids:clauses.append([-d,A[e,x]]+[B[i,x] for i in e])
            for i in e:
                for c in one(ids):clauses.append([-B[i,x]]+c)
            for c in one(ids,2):clauses.append([-A[e,x]]+c)
    # Both targets vertex transitive, with arbitrary permutations on N(0).
    z=sorted(T[0])
    for i,j in [(0,i) for i in T if i]+list(zip(z,z[1:])):
        clauses.extend([-B[i,x],-B[j,y]] for x in v for y in v if x>=y)
    with engine(bootstrap_with=clauses) as s:
        if not s.solve():return None
        model=set(s.get_model())
    b={i:x for (i,x),q in B.items() if q in model}
    paths=[]
    seen=set(b.values())
    for i,j in E:
        L=nx.Graph(f for (e,f),q in D.items() if e==(i,j) and q in model)
        path=nx.shortest_path(L,b[i],b[j])
        assert seen.isdisjoint(path[1:-1])
        seen.update(path[1:-1])
        paths.append(path)
    return paths

def ears(g,F):
    # Each augmentation is a single odd ear or two vertex-disjoint odd ears.
    a,b=min(F)
    base=nx.Graph([(a,b)])
    def covered(J):
        return all(2*len(mm(without(J,e)))==len(J)-2 for e in J.edges)
    out=[[[a,b]]]
    while len(base)<len(g) or len(base.edges)<len(g.edges):
        opts=[]
        for a,b in combinations(sorted(base),2):
            R=g.subgraph((set(g)-set(base))|{a,b})
            for path in nx.all_simple_paths(R,a,b):
                if len(path)%2==0 and (len(path)>2 or not base.has_edge(a,b)):
                    opts.append(path)
        opts.sort(key=lambda p:(len(p),p))
        def choices():
            for p in opts:yield [p]
            for p,q in combinations(opts,2):
                if set(p).isdisjoint(q):yield [p,q]
        for choice in choices():
            J=base.copy()
            for path in choice:nx.add_path(J,path)
            if len(mm(without(g,J)))*2==len(g)-len(J) and covered(J):
                base=J
                out.append(choice)
                break
        else:raise AssertionError("no ear")
    return out

def main():
    for label,g,W in list(saved())[1:]:
        Fs=sorted(perfect(g,set(g)),key=lambda F:sorted(F))
        assert isbrick(g) and maximum_score(g,W)==2
        print('brick',label,'PM',len(Fs),'planar',nx.check_planarity(g)[0],'connectivity',nx.node_connectivity(g))
        print('W',sorted(W))
        y,Z=dual(g,W)
        print('2y',[y[i] for i in range(len(g))])
        for S,t in Z.items():
            cross=lambda F:sum((x in S)!=(v in S) for x,v in F)
            print('shore',sorted(S),'2z',t,'(cross,score)',sorted(Counter((cross(F),len(F&W)) for F in Fs).items()))
            assert all(t*(cross(F)-1)<=4-2*len(F&W) for F in Fs)
        for i,F in enumerate(Fs):
            print('F',i,sorted(F),'score',len(W&F))
        print('Pfaffian',pfaffian(g,Fs))
        for k in (2,3):
            print('vertex cuts',k,[p for p in combinations(g,k) if not nx.is_connected(without(g,p))])
            print('edge cuts',k,[p for p in combinations(g.edges,k) if not nx.is_connected(nx.restricted_view(g,[],p))])
        print('ears',ears(g,Fs[0]))
        for name,T in [('K33',nx.complete_bipartite_graph(3,3)),('Petersen',nx.petersen_graph())]:
            results=[]
            for engine in (Cadical195,Glucose4):
                paths=minor(g,T,engine)
                results.append(bool(paths))
                print('minor',name,engine.__name__,paths)
            assert results[0]==results[1]
    print('PASS')

if __name__=='__main__':
    assert __debug__
    with (HERE/'anatomy.log').open('w',buffering=1) as sys.stdout:main()
