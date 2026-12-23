"""Execute sat.run with an exact fast negative test for windmill inputs.
No modification to either SAT solver, formula or graph family.
"""
import sat
import sys
from collections import Counter

def reject(g,fs,c):
    if original(g,fs,c):return True
    # Deleting a single vertex leaves q triangles. Any (nu-1)-matching
    # selects at least q-1 internal edges. Attach to an unused triangle.
    for x in g:
        if g.degree(x)<3:continue
        h=sat.without(g,[x])
        blocks=list(sat.nx.connected_components(h))
        if len(blocks)-1<c:continue
        if all(len(b)==3 and h.subgraph(b).number_of_edges()==3 and set(g[x])&b for b in blocks):
            saved[(len(g),c)]+=1
            return True
    # For the remaining small deficient cases, prefilter by a separate
    # exhaustive search. Membership masks track common extension by an F.
    n=len(fs[0])
    if len(g)>2*n and len(g)<=16:
        masks=Counter()
        for i,f in enumerate(fs):
            for e in f:masks[e]|=1<<i
        def possible(v,t,levels):
            if t==0:return True
            if len(v)<2*t:return False
            x=min(v,key=lambda a:len(v.intersection(g[a])))
            if len(v)>2*t and possible(v-{x},t,levels):return True
            for y in v.intersection(g[x]):
                mask=masks[sat.edge(x,y)]
                if levels[-1]&mask:continue
                nxt=[levels[0]]+[b|(a&mask) for a,b in zip(levels,levels[1:])]
                if possible(v-{x,y},t-1,nxt):return True
            return False
        if not possible(set(g),n-1,[(1<<len(fs))-1]+[0]*(c-1)):
            saved[(len(g),c)]+=1
            return True
    return False

if __name__=='__main__':
    saved=Counter()
    original=sat.mean_reject
    sat.mean_reject=reject
    with open('sat.log','w',buffering=1) as file:
        sys.stdout=file
        sat.run()
        print('additional negative tests',sorted(saved.items()))
        sys.stdout=sys.__stdout__
    print('additional negative tests',sorted(saved.items()))
