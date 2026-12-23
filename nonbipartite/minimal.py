"""Minimize a planar 1-extendable obstruction by taking the union of three PMs."""
from check import *
from itertools import product

m=((0,1),(2,3),(4,5))
p=list(matchings(nx.complete_graph(8),set(range(8))))
best={}
for family in product(*[[z for z in p if a in z and (6,7) not in z] for a in m]):
    edges=set().union(*family)
    if any((edge(6,a) in edges and edge(7,b) in edges) or
           (edge(6,b) in edges and edge(7,a) in edges) for a,b in m):
        continue
    g=nx.Graph(sorted(edges))
    if nx.is_bipartite(g) or not nx.is_connected(g):
        continue
    yes,cert=nx.check_planarity(g)
    if yes:
        cert.check_structure()
    if yes not in best or len(edges)<len(best[yes][0]):
        best[yes]=(edges,family)
for yes,(es,ps) in best.items():
    g=nx.Graph(sorted(es))
    validate(g,yes)
    print("planar",yes,"edges",sorted(es),"PMs",ps,"witness",shortest(g,6,7,m))
    t=exact(g,range(1,5))
    print("R",1+max(k for k in t if t[k]),"both solvers",two_sat(g,range(1,5),t,list(combinations(range(8),2)),[(6,7,m,3)]))

