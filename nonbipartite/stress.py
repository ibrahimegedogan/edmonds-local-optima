"""Every-pair comparison, with extra bipartite cases and explicit long exterior ears."""
import random
from collections import Counter
from torso import *


def inputs(rng):
    seen=set()
    for bip,total in [(True,280),(False,110)]:
        done=0
        while done<total:
            n=rng.choice((8,10,12))
            g=nx.Graph()
            g.add_edges_from((i,i+1) for i in range(0,n,2))
            p=rng.uniform(.23,.55) if bip else rng.uniform(.15,.32)
            for i,j in combinations(range(n),2):
                if (not bip or (i-j)%2) and rng.random()<p:
                    g.add_edge(i,j)
            if not nx.is_connected(g) or nx.is_bipartite(g)!=bip or not nx.check_planarity(g)[0]:
                continue
            key=frozenset(edge(u,v) for u,v in g.edges)
            if key not in seen:
                seen.add(key)
                done+=1
                yield ("bipartite" if bip else "general"),g
    for k in (3,4):
        for arms in range(1,5):
            g=nx.Graph()
            for _ in range(arms):
                start=max(g,default=1)+1
                nx.add_path(g,[0]+list(range(start,start+2*k-2))+[1])
                # An exterior path of odd length > 2k-1 joins the ends of the first
                # matched step. Alternating around it permits that step to be absent.
                a=len(g)
                nx.add_path(g,[start]+list(range(a,a+2*k))+[start+1])
            yield "ears",g
            j=max(g)
            g.add_edge(j,j-2)
            yield "ears_odd",g


if __name__=="__main__":
    seed=random.Random(531073)
    st=Counter()
    for name,g in inputs(seed):
        validate(g)
        st[name]+=1
        if name.startswith("ears"):
            # Check all unrestricted SAT instances using the exact far-pair
            # shortcut where possible. Enumerate the specified pair separately.
            pairs=[(0,1)]
            data={k:set() for k in (3,4)}
            for k in data:
                far=next((p for p in combinations(g,2) if nx.shortest_path_length(g,*p)>2*k-1 and pm(g,p)),None)
                if far:
                    data[k].add(edge(*far))
                else:
                    data[k]=exact(g,[k])[k]
                for z in matchings(g,set(g)-{0,1}):
                    if len(shortest(g,0,1,z))//2>k:
                        data[k].add((0,1))
                        break
        else:
            pairs=list(combinations(sorted(g),2))
            data=exact(g,[3,4])
        calls,_=two_sat(g,[3,4],data,pairs)
        st["solver_calls"]+=calls
        for k in (3,4):
            for x,y in pairs:
                b=prescribed(g,x,y,k,st)
                assert b==((x,y) in data[k]),(name,k,x,y,sorted(g.edges))
                st["prescribed"]+=1
                st["yes_k"+str(k)]+=b
            if not name.startswith("ears"):
                answer=any(localized(g,y,k,stats=st) for y in g)
                assert answer==bool(data[k])
                st["unrestricted"]+=1
        if name.startswith("ears"):
            print(name,len(g),"prescribed outcomes",[(0,1) in data[k] for k in (3,4)],flush=True)
        elif (st["bipartite"]+st["general"])%50==0:
            print("ordinary",st["bipartite"]+st["general"],"checked pairs/budgets",st["prescribed"],flush=True)
    print(dict(sorted(st.items())))
    print("PASS")

