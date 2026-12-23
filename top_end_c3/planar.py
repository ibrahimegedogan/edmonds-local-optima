"""Finite synthesis only. Limits are candidate-model counts, not exclusions."""
from common import *
from verify import isbrick
from sat import maximums

def search(n,limit):
    V=set(range(2*n))
    E=sorted(combinations(sorted(V),2))
    W=normal(n,2)
    diag={(i,i+1) for i in range(0,2*n,2)}
    I=IDPool()
    X={e:I.id(e) for e in E}
    cnt=Counter()
    with Cadical195() as s:
        for e in W|diag:s.add_clause([X[e]])
        for x in V:
            es=[X[e] for e in E if x in e]
            s.append_formula(CardEnc.atleast(es,3,vpool=I).clauses)
            s.append_formula(CardEnc.atmost(es,4,vpool=I).clauses)
        for p in E:
            T={e:I.id((p,e)) for e in E if set(e).isdisjoint(p)}
            for e in T:s.add_clause([-T[e],X[e]])
            for v in V-set(p):
                s.append_formula(CardEnc.equals([T[e] for e in T if v in e],1,vpool=I).clauses)
        for _ in range(limit):
            if not s.solve():
                print('EXHAUSTED',n,dict(cnt))
                return
            pos=set(s.get_model())
            g=nx.Graph([e for e in E if X[e] in pos])
            if maximum_score(g,W)>2:
                cnt['pm']+=1
                for F in maximums(g,V,n):
                    if len(F&W)>2:s.add_clause([-X[e] for e in F-W-diag])
                continue
            if nx.node_connectivity(g)<3:
                cnt['connectivity']+=1
                cut=nx.minimum_node_cut(g)
                U=next(nx.connected_components(without(g,cut)))
                s.add_clause([X[edge(a,b)] for a in U for b in V-U-cut])
                continue
            ok,H=nx.check_planarity(g,True)
            if ok:
                assert isbrick(g)
                print('FOUND',n,dict(cnt),sorted(edge(x,y) for x,y in g.edges))
                return
            cnt['kuratowski']+=1
            s.add_clause([-X[edge(a,b)] for a,b in H.edges])
        print('LIMIT',n,dict(cnt))
if __name__=='__main__':
    assert __debug__
    with (HERE/'planar.log').open('w',buffering=1) as sys.stdout:
        for n in [5,6,7,8,9,10,11]:search(n,400)
        print('PASS')
