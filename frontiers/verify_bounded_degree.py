"""Fixed seed corpus. Every matching is scored by independent simple-path tests."""
from random import Random
from collections import Counter
from itertools import combinations, product
from local import (nx, fixed, maximum, pack_decide, oracle, cone_decide, ball,
                   all_matchings, label_dp)

rng=Random(171723)
counts=Counter()


def truth(G):
    # Enumerate simple paths in the INPUT graph before choosing any matching.
    # For a free pair only the alternating interior edges need be required.
    paths=[]
    def extend(path):
        if len(path)%2==0 and path[0]<path[-1]:
            req=frozenset(tuple(sorted(path[j:j+2])) for j in range(1,len(path)-1,2))
            paths.append((len(path)//2,path[0],path[-1],req))
        if len(path)<8:
            for u in G[path[-1]]:
                if u not in path:
                    extend(path+[u])
    for u in G:
        extend([u])
    paths.sort()
    costs={}
    for A in all_matchings(G,set(G)):
        counts['matchings']+=1
        F=frozenset(G)-{u for e in A for u in e}
        z=next((j for j,x,y,Q in paths if x in F and y in F and Q<=A),5)
        costs[F]=max(costs.get(F,0),z)
    return costs


def test(G, left, tag, full=False, dp=False, pack=False, blossom=False):
    assert max(dict(G.degree()).values(),default=0)<=3
    counts[tag]+=1
    if len(G) and not nx.is_connected(G):
        counts['disconnected']+=1
    if any(G.degree(x)==1 for x in G):
        counts['leaf']+=1
    if any(G.degree(x)==0 for x in G):
        counts['isolated']+=1
    P=maximum(G)
    n=len(G)
    nu=len(P)//2
    delta=n-2*nu
    costs=truth(G)
    assert min(map(len,costs))==delta
    pm=oracle(G,blossom)
    if blossom:
        counts['blossom graphs']+=1
    for k in (1,2,3,4):
        if left is not None and not delta:
            answer=any(len(F)==2 and c>k for F,c in costs.items())
            assert answer==cone_decide(G,left,P,k,stats=counts)
            counts['PM decisions']+=1
            if dp:
                assert answer==cone_decide(G,left,P,k,label_dp)
                counts['tree DP']+=1
        for a in range(1,nu+1 if full else min(2,nu+1)):
            f=delta+2*a
            answer=any(c>k and len(F)>=f for F,c in costs.items())
            assert answer==any(c>k and len(F)==f for F,c in costs.items())
            if pack:
                assert pack_decide(G,P,a,k,counts)==answer
                counts['packing comparisons']+=1
            if left is None:
                sets=combinations(G,f)
            else:
                sets=(u+v for u,v in product(combinations(left,len(left)-nu+a),
                         combinations(set(G)-left,n-len(left)-nu+a)))
            for seq in sets:
                F=frozenset(seq)
                if len(F)==2 and seq[1] in ball(G,[seq[0]],2*k-3):
                    counts['near y']+=1
                    if not G.has_edge(*seq):
                        counts['near nonedge']+=1
                ans=fixed(G,F,k,pm,left)
                assert ans==(costs.get(F,0)>k),(G.edges,F,k)
                counts['fixed free sets']+=1
                if left is not None and full:
                    assert ans==fixed(G,F,k,pm)
                    counts['also general']+=1


def bip(n,edges,tag,**kwargs):
    G=nx.empty_graph(2*n)
    G.add_edges_from((i,j+n) for i,j in edges)
    test(G,set(range(n)),tag,**kwargs)


def main():
    for n in range(4):
        E=list(product(range(n),repeat=2))
        for z in range(1<<len(E)):
            bip(n,[e for i,e in enumerate(E) if (z>>i)&1],'all bip n<=3',
                full=True,pack=True,dp=True,blossom=(z%37==0))
    for n in range(1,6):
        E=list(combinations(range(n),2))
        for z in range(1<<len(E)):
            G=nx.empty_graph(n)
            G.add_edges_from(e for i,e in enumerate(E) if (z>>i)&1)
            if max(dict(G.degree()).values())<=3:
                test(G,None,'all general N<=5',full=True,pack=True,blossom=(z%13==0))
    print('tiny',dict(counts),flush=True)
    for t in range(2100):
        n=rng.randrange(4,8)
        E={(i,i) for i in range(n)}
        if t%3==0:
            while True:
                p,q=rng.sample(range(n),n),rng.sample(range(n),n)
                if all(len({i,p[i],q[i]})==3 for i in range(n)):
                    break
            E.update(enumerate(p))
            E.update(enumerate(q))
            tag='cubic PM'
        else:
            for _ in range(2):
                E.update((i,v) for i,v in enumerate(rng.sample(range(n),n))
                         if rng.random()<0.78)
            tag='subcubic PM'
        bip(n,E,tag,dp=(t%47==0 and n<=5),pack=(t%32==0 and n<=5),
            full=t%53==0 and n<=5,blossom=t%101==0)
        if t%500==0:
            print('random bipartite',t,flush=True)
    for t in range(320):
        n=rng.randrange(6,11)
        G=nx.empty_graph(n)
        if t%2==0:
            G.add_edges_from((i,i+1) for i in range(0,n-1,2))
        pairs=list(combinations(G,2))
        rng.shuffle(pairs)
        for i,j in pairs:
            if G.degree(i)<3 and G.degree(j)<3 and rng.random()<0.38:
                G.add_edge(i,j)
        test(G,None,'random general',full=t%8==0,pack=t%3==0,blossom=t%17==0)
    for n in range(2,8):
        for skip in range(1,n):
            E={(i,(i+j)%n) for i in range(n) for j in (0,1,skip)}
            bip(n,E,'circulant',pack=n<=4)
        bip(n,[(i,i) for i in range(n)]+[(i+1,i) for i in range(n-1)],'path',pack=True)
    print('PASS seed 171723')
    for key,value in sorted(counts.items()):
        print(key,value)


if __name__=='__main__':
    main()
