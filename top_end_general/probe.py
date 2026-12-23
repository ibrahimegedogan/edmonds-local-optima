"""Search for ambiguity after conditioning on a common exterior edge."""
from random import Random
from itertools import combinations
from collections import Counter

def pms(adj,mask):
    if not mask:
        yield frozenset()
        return
    x=(mask&-mask).bit_length()-1
    rem=mask^(1<<x)
    opts=adj[x]&rem
    while opts:
        i=opts&-opts
        for rest in pms(adj,rem^i):
            yield rest|{(x,i.bit_length()-1)}
        opts^=i

def probe(n,trials,seed):
    rng=Random(seed)
    T=2*n-2
    diag=set((i,i+1) for i in range(0,T,2))
    W=frozenset((i,i+1) for i in range(1,T-1,2))
    E=sorted(set(combinations(range(T+2),2))-diag-W-{(T,T+1)})
    E=[(i,j) for i,j in E if j>=T or i%2 or not j%2]
    counts=Counter()
    def record(k):
        counts[k]+=1
        if counts[k]==1:
            print("example",k, n, sorted(edges), "other",sorted(Y),"max",sorted(map(sorted,whole)))
    for _ in range(trials):
        rng.shuffle(E)
        adj=[0]*(T+2)
        edges=set()
        def add(i,j):
            adj[i]|=1<<j
            adj[j]|=1<<i
            edges.add((i,j))
        for i,j in diag|W|{(T,T+1)}: add(i,j)
        for i,j in E[:rng.randrange(n,4*n)]:
            add(i,j)
            if any(len(f&W)+int((T,T+1) in f)>1 for f in pms(adj,(1<<(T+2))-1)):
                edges.remove((i,j))
                adj[i]^=1<<j
                adj[j]^=1<<i
        whole=list(pms(adj,(1<<(T+2))-1))
        base=set().union(*pms(adj,(1<<T)-1))
        allowed=set().union(*whole)
        for Y in pms(adj,(1<<(T-1))-2):
            if Y==W or Y&base: continue
            a=W-Y
            b=Y-W
            record("alt")
            if a&allowed: record("lost")
            if b&allowed: record("new")
            if (a&allowed) and (b&allowed): record("both")
            if any(len(f&Y)>1 for f in whole):
                record("bad")
                if (a&allowed): record("trade")
                if len(b&allowed)<=len(a&allowed): record("minbad")
                if not any(len(f&Y)>1 and f&W&Y for f in whole): record("internal")
                if any(len(f&Y)>1 and f&W&Y for f in whole): record("external")
            elif (a&allowed) and (b&allowed): record("twogood")
    print("probe",n,trials,seed,sorted(counts.items()))
if __name__=="__main__":
    for n in range(4,9): probe(n,3000,50+n)
