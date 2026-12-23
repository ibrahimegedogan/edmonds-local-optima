"""Deterministic cross-checks on general graphs; run with CPython 3.12 -B."""
import random
from collections import Counter
from torso import *

KS=range(1,5)


def cases(rng):
    for g in nx.graph_atlas_g():
        if len(g) in (2,4,6) and pm(g):
            yield "atlas",g
    for n in (4,6,8,10,12):
        yield "wheel",nx.wheel_graph(n)
    yield "Petersen",nx.petersen_graph()
    yield "prism",nx.circular_ladder_graph(5)
    yield "K6",nx.complete_graph(6)
    for n in (4,6,8):
        yield "odd petals",nx.Graph(list(nx.cycle_graph(n-1).edges)+[(0,n-1)])
    seen=set()
    for name,total in [("planar",410),("triangulated",60),("bipartite",68),("outside",43),("nonplanar",24)]:
        done=0
        while done<total:
            n=rng.choice([8,8,10,10,12] if name=="outside" else [8,8,8,10])
            g=nx.Graph()
            g.add_nodes_from(range(n))
            g.add_edges_from((v,v+1) for v in range(0,n,2))
            if name=="triangulated":
                g.add_edges_from(nx.complete_graph(4).edges)
                faces=list(combinations(range(4),3))
                for i in range(4,n):
                    f=faces.pop(rng.randrange(len(faces)))
                    g.add_edges_from((i,v) for v in f)
                    faces.extend((*a,i) for a in combinations(f,2))
                # The initial PM could add non-planar edges. Filter below.
            else:
                p=rng.uniform(.18,.45) if name!="nonplanar" else .56
                if name=="outside":
                    g.add_edges_from([(0,2),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(4,7)])
                    g.remove_edge(0,1)
                    g.add_edge(1,3)
                for i,j in combinations(g,2):
                    if name=="bipartite" and (i-j)%2==0:
                        continue
                    if name=="outside" and (i<4 or j<4):
                        continue
                    if rng.random()<p:
                        g.add_edge(i,j)
            if not nx.is_connected(g) or nx.is_bipartite(g)!=(name=="bipartite"):
                continue
            if nx.check_planarity(g)[0]!=(name!="nonplanar") or not pm(g):
                continue
            key=(n,tuple(sorted(map(lambda e:edge(*e),g.edges))))
            if key in seen:
                continue
            seen.add(key)
            done+=1
            yield name,g


def all_paths(g,x,y,m):
    p=mate(m)
    def visit(s):
        a=s[-1]
        for b in g[a]:
            if b==y:
                yield s+(b,)
            elif b in p and b not in s and p[b] not in s:
                yield from visit(s+(b,p[b]))
    yield from visit((x,))


def test(g,name,rng,st):
    planar=validate(g,None)
    nonb=not nx.is_bipartite(g)
    st["graphs"]+=1
    st["planar_nonbip"]+=int(planar and nonb)
    st["planar_bip"]+=int(planar and not nonb)
    st["triangulations"]+=int(planar and g.number_of_edges()==3*len(g)-6)
    vs=sorted(g)
    parts={y:ge(g,y) for y in vs}
    data={k:set() for k in KS}
    pairs=list(combinations(vs,2))
    for y,(d,a,c) in parts.items():
        assert pm(g.subgraph(c))
        st["C_nonempty"]+=bool(c)
        st["apparent_leak"]+=int(any(u in g[y] for u in c) and
                                   any(v in g[u] for u in c for v in a))
        st["odd_D_components"]+=sum(len(s)>=3 for s in nx.connected_components(g.subgraph(d)))
    for x,y in pairs:
        d,a,c=parts[y]
        by_core={}
        for m in matchings(g,set(g)-{x,y}):
            st["near"]+=1
            cost=len(shortest(g,x,y,m))//2
            assert rectangle(g,x,y,m)==(cost>3)
            assert x in d and y in parts[x][0]
            assert all((u in c)==(v in c) for u,v in m)
            core=frozenset(e for e in m if e[0] not in c)
            assert by_core.setdefault(core,cost)==cost
            for p in all_paths(g,x,y,m):
                assert set(p[::2])<=d and c.isdisjoint(p)
                assert set(p[1::2])<=parts[x][0] and parts[x][2].isdisjoint(p)
                st["augmentations"]+=1
            for k in KS:
                if cost>k:
                    data[k].add((x,y))
        for k in [1,2]:
            assert low(g,x,y,k)==((x,y) in data[k])
            st["PM_deletion"]+=1
    calls,clauses=two_sat(g,KS,data,pairs)
    st["SAT_calls"]+=calls
    st["odd_path_clauses"]+=clauses
    # Use all pairs on the small atlas. Else rotate through a random pair, a YES,
    # a nonadjacent NO if available, and a randomly selected pivot.
    for k in [3,4]:
        yes=sorted(data[k])
        no=[p for p in pairs if p not in data[k] and p[1] not in g[p[0]]]
        todo=set(pairs if len(g)<=6 else [rng.choice(pairs)])
        for z in (yes,no):
            if z:
                todo.add(rng.choice(z))
        for x,y in sorted(todo):
            ok=prescribed(g,x,y,k,st)
            assert ok==((x,y) in data[k]),(name,k,x,y,"torso",sorted(g.edges))
            st["torso"]+=1
            st["torso_yes"]+=ok
        pivot=rng.choice(vs)
        for y in (vs if len(g)<=6 else [pivot]):
            ans=localized(g,y,k,parts[y],st)
            assert ans==any(y in p for p in data[k]),(name,k,y,"GE",sorted(g.edges))
            st["GE_pivots"]+=1
            st["GE_yes"]+=ans
        # Also run the unrestricted algorithm with ordinary early termination.
        assert any(localized(g,y,k,parts[y],st) for y in vs)==bool(yes)
        st["GE_global"]+=1
        st["global_yes_k"+str(k)]+=bool(yes)


if __name__=="__main__":
    print("NetworkX",nx.__version__,"PySAT",pysat.__version__,"cadical195 g4 seed 770313")
    rng=random.Random(770313)
    st=Counter()
    classes=Counter()
    for name,g in cases(rng):
        test(g,name,rng,st)
        classes[name]+=1
        if st["graphs"]%50==0:
            print(st["graphs"],name,"matching count",st["near"],"solver calls",st["SAT_calls"],flush=True)
    print("classes",dict(classes))
    print("totals",dict(sorted(st.items())))
    print("PASS")

