"""Shared test infrastructure. Run with -B, Python 3.12."""
from pathlib import Path
import sys, ast
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'top_end_general'
sys.path[1:1] = [str(HERE.parent/'frontiers'/'.deps'), str(OLD)]
import networkx as nx
from itertools import combinations, product
from collections import Counter, defaultdict
from pysat.solvers import Cadical195, Glucose4
from pysat.card import CardEnc, IDPool
from structure import edge, mm, without, nodes, maximum_score, perfect

def saved():
    for line in (OLD/'brick.log').read_text().splitlines():
        if "FOUND" in line:
            n,h = map(int,line.split()[:2])
            g=nx.Graph()
            g.add_nodes_from(range(2*n))
            g.add_edges_from(ast.literal_eval(line[line.index('['):]))
            yield f"{n}_{h}", g, normal(n,h)

def normal(n,h):
    return {(i,i+1) for i in range(1,2*(n-h)-1,2)} | {(i,i+1) for i in range(2*(n-h),2*n,2)}

def dual(g,W):
    """Read the final blossom LP multipliers. Independently check every inequality in doubled units."""
    captured={}
    def trace(frame,event,arg):
        if event=='return' and frame.f_code.co_name=='max_weight_matching' and 'blossomdual' in frame.f_locals:
            captured.update(frame.f_locals)
    prev=sys.getprofile()
    try:
        sys.setprofile(trace)
        F=mm(g,lambda e:int(e in W))
    finally:
        sys.setprofile(prev)
    assert len(F)*2==len(g)
    y=captured['dualvar'].copy()
    Z=Counter()
    for b,t in captured['blossomdual'].items():
        if t:
            S=frozenset(b.leaves())
            for v in S: y[v]+=t
            if len(S)==len(g)-1:
                y[next(iter(set(g)-S))]-=t
            else: Z[S]+=t
    assert all(t>0 and len(S)%2 for S,t in Z.items())
    assert all(not S&T or S<=T or T<=S for S,T in combinations(Z,2))
    assert sum(y.values())-sum(Z.values())==2*len(W&F)
    for x,v in g.edges:
        assert y[x]+y[v]>=2*(edge(x,v) in W)+sum(t for S,t in Z.items() if (x in S)!=(v in S))
    return y,Z
