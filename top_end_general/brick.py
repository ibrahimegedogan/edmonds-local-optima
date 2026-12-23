"""Synthesis only. A fixed witness is legitimate for graph generation.
All positive graphs are separately submitted to unrestricted SAT."""
from structure import *
from verify import isbrick
from sat import maximums,check,Cadical195,Glucose4,CardEnc,IDPool
from itertools import combinations
from time import perf_counter
def synth(n,h=1,seconds=15,deg=0):
    I=IDPool()
    v=range(2*n)
    E=list(combinations(v,2))
    W={(i,i+1) for i in range(1,2*(n-h)-1,2)}|{(i,i+1) for i in range(2*(n-h),2*n,2)}
    B={(i,i+1) for i in range(0,2*n,2)}
    s=Cadical195()
    for e in E:I.id(e)
    for e in B|W:s.add_clause([I.id(e)])
    for i in v:
        ids=[I.id(e) for e in E if i in e]
        s.append_formula(CardEnc.atleast(ids,bound=3,vpool=I).clauses)
        if deg:s.append_formula(CardEnc.atmost(ids,bound=deg,vpool=I).clauses)
    for pair in E:
        D=[e for e in E if not set(e)&set(pair)]
        for e in D:s.add_clause([-I.id((pair,e)),I.id(e)])
        for i in set(v)-set(pair):
            s.append_formula(CardEnc.equals([I.id((pair,e)) for e in D if i in e],bound=1,vpool=I).clauses)
    rounds=0
    start=perf_counter()
    while s.solve():
        rounds+=1
        pos=set(s.get_model())
        g=nx.Graph()
        g.add_nodes_from(v)
        g.add_edges_from(e for e in E if I.id(e) in pos)
        if perf_counter()-start>seconds:
            print(n,h,deg,"LIMIT",rounds,flush=True)
            s.delete()
            return
        if maximum_score(g,W)>h:
            batch=0
            for F in maximums(g,set(v),n):
                if len(F&W)>h:
                    s.add_clause([-I.id(e) for e in sorted(F-W-B)])
                    batch+=1
                    if batch>=80:break
            assert batch
            continue
        if nx.node_connectivity(g)<3:
            K=nx.minimum_node_cut(g)
            comps=list(nx.connected_components(without(g,K)))
            s.add_clause([I.id(edge(x,y)) for x in comps[0] for y in set(v)-K-comps[0]])
            continue
        assert isbrick(g)
        Fs=list(maximums(g,set(g),n))
        for c in (1,2,3):
            assert check(g,Fs,c,Cadical195)==check(g,Fs,c,Glucose4)==(structural(g,c) is not None)
        print(n,h,deg,"FOUND",rounds,"planar",nx.check_planarity(g)[0],"PM",len(Fs),sorted(g.edges),flush=True)
        break
    else:
        print(n,h,deg,"EXHAUSTED",rounds,flush=True)
    s.delete()
if __name__=="__main__":
    for i in range(4,10):synth(i,1,8)
    for i in (6,7,8,9):synth(i,2,8,4)
    print("PASS")
