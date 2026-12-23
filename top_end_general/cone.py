"""Factor-critical column synthesis with the exposed-set consequence.
All real edge variables remain present. No prescribed diagonal or PM counts.
"""
from itertools import combinations
from sat import CardEnc, IDPool, Cadical195, Glucose4, nx, edge, mm, maximum_score, without
import sys

def test(w,engine):
    V=set(range(2*w+3))
    W=[(2*i,2*i+1) for i in range(w)]
    T=set(range(2*w,len(V)))
    I=IDPool()
    E={e:I.id(e) for e in combinations(sorted(V),2)}
    formula=[[E[e]] for e in W]+[[-E[e]] for e in combinations(sorted(T),2)]
    for v in sorted(V):
        pm={e:I.id(('exit',v,e)) for e in E if v not in e}
        for e in pm:formula.append([-pm[e],E[e]])
        for x in V-{v}:
            formula.extend(CardEnc.equals([pm[e] for e in pm if x in e],bound=1,vpool=I).clauses)
    # For each e there must be an independent subset S of the three
    # holes with |N(S) minus e| <= |S|-1. See report section 9.
    for e in W:
        choices=[]
        for k in (1,2,3):
            for S in combinations(sorted(T),k):
                z=I.id(('choice',e,S))
                choices.append(z)
                # FC and the cardinality make both endpoints necessary.
                for y in e:formula.append([-z]+[E[edge(x,y)] for x in S])
                contacts=[]
                for y in V-T-set(e):
                    q=I.id(('neighbor',e,S,y))
                    contacts.append(q)
                    for x in S:formula.append([-E[edge(x,y)],q])
                for c in CardEnc.atmost(contacts,bound=k-1,vpool=I).clauses:
                    formula.append([-z]+c)
        formula.append(choices)
    with engine(bootstrap_with=formula) as solver:
        while solver.solve():
            model=set(solver.get_model())
            g=nx.Graph()
            g.add_nodes_from(V)
            g.add_edges_from(e for e in E if E[e] in model)
            F=mm(g,lambda e:int(e in W))
            if len(set(F)&set(W))<=1:
                assert all(len(mm(without(g,[x])))==w+1 for x in V)
                return sorted(g.edges)
            solver.add_clause([-E[e] for e in F])
    return None

def run():
    assert __debug__
    g=nx.complete_graph(6)
    for i in range(3):g.add_edges_from([(6+i,2*i),(6+i,2*i+1)])
    assert all(len(mm(without(g,[x])))==4 for x in g)
    assert maximum_score(g,{(0,1),(2,3),(4,5)})==1
    print('local equality K6 plus three degree-two terminals')
    for w in (3,4,5,6,11,12):
        for engine in (Cadical195,Glucose4):
            result=test(w,engine)
            assert (result is not None)==(w==3)
            print(engine.__name__,2*w+3,'SAT' if result else 'UNSAT',result or '-')
    print('PASS')

if __name__=='__main__':
    with open('cone.log','w',buffering=1) as f:
        sys.stdout=f
        run()
        sys.stdout=sys.__stdout__
