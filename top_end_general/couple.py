"""c=3 two-brick and restoration probes, independent of the c=2 DP."""
from crosscheck import *
from examples import switches
from itertools import combinations
from sat import CardEnc,IDPool
from verify import isbrick
from structure import perfect,without

def coupled(g,h,links,engine):
    G=nx.compose(g,nx.relabel_nodes(h,{x:x+len(g) for x in h}))
    G.add_edges_from((x,len(g)+y) for x,y in links)
    n=len(G)//2
    p=IDPool()
    E={edge(x,y):p.id(edge(x,y)) for x,y in G.edges}
    holes={x:p.id(x) for x in G}
    C=CardEnc.equals(list(holes.values()),bound=2,vpool=p).clauses
    for x in G:
        C.extend(CardEnc.equals([holes[x]]+[E[edge(x,y)] for y in G[x]],bound=1,vpool=p).clauses)
    # Seed separation with every product PM, including the necessary
    # mixed triples. Extra PMs from the coupling are separated lazily.
    bad=set()
    for a in perfect(g,set(g)):
        for b in perfect(h,set(h)):
            f=sorted([E[e] for e in a]+[E[x+len(g),y+len(g)] for x,y in b])
            bad.update(combinations(f,3))
    C.extend([[-x,-y,-z] for x,y,z in bad])
    with engine(bootstrap_with=C) as solver:
        rounds=0
        while solver.solve():
            rounds+=1
            model=set(solver.get_model())
            W={e for e in E if E[e] in model}
            assert len(W)==n-1 and len(nodes(W))==2*len(W)
            F=mm(G,lambda e:int(e in W))
            if len(W&F)<=2:return True,rounds
            if engine is Cadical195:
                print('separate',len(g),len(h),len(links),'W',sorted(W),'F',sorted(F),'score',len(W&F))
            for T in combinations(F,3):solver.add_clause([-E[e] for e in T])
    return False,rounds

def main():
    assert __debug__
    s=switches()
    w=[{(1,2),(3,4),(5,6)},{(1,3),(2,4),(5,6)}]
    a=without(s,[8,9])
    assert [maximum_score(a,m) for m in w]==[0,0]
    assert [maximum_score(s,m|{(8,9)}) for m in w]==[1,2]
    assert [cost(s,m|{(8,9)}) for m in w]==[4,3]
    print('restoration 0 0 -> 1 2 costs 4 3')
    pieces=[]
    for _,name,g in bricks():
        if not name.endswith('_2'):continue
        assert isbrick(g)
        n=len(g)//2
        F=list(perfect(g,set(g)))
        scores=[]
        for d in range(1,5):
            scores.append(min(max(len(w&f) for f in F) for w in maximums(g,set(g),n-d)))
        assert scores[0]==2
        print('local',name,'minima',scores)
        pieces.append(nx.convert_node_labels_to_integers(g,ordering='sorted'))
    totals=Counter()
    for i,g in enumerate(pieces):
        for j,h in enumerate(pieces[i:],i):
            for r in (1,2,3,4,6,8):
                links=[(k,k) for k in range(r)]
                x,q=coupled(g,h,links,Cadical195)
                y,p=coupled(g,h,links,Glucose4)
                assert x==y
                totals['yes' if x else 'no']+=1
                print('couple',i,j,r,int(x),q,p)
    print(dict(totals))
    print('PASS')

if __name__=='__main__':
    with open('couple.log','w',buffering=1) as f:
        sys.stdout=f
        main()
        sys.stdout=sys.__stdout__
