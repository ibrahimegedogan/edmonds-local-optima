"""A second test formulation. Explicitly list the alternating path obstructions.
Requires python-sat. This module imports neither previous graph builder nor BFS.
"""
from itertools import combinations
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
loc=here.parents[2]/'tmp/matching_test/packages'
if loc.exists():sys.path.insert(0,str(loc))
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def decide(left,right,edges,k,limit):
    if limit<0:return False
    pool=IDPool()
    V=left+right
    adj=[[] for i in range(V)]
    ids={}
    clauses=[]
    for a,b in edges:
        b+=left
        adj[a].append(b)
        adj[b].append(a)
        ids[a,b]=ids[b,a]=pool.id(('edge',a,b))
    for i in range(V):
        for a,b in combinations(adj[i],2):
            clauses.append([-ids[i,a],-ids[i,b]])
    # Enumerate simple paths in the graph, without a prospective matching.
    # If both ends are free, at least one even-position edge must be absent.
    def walk(path):
        i=path[-1]
        if len(path)%2==0:
            c=[ids[path[0],j] for j in adj[path[0]]]+[ids[i,j] for j in adj[i]]
            c.extend(-ids[path[j],path[j+1]] for j in range(1,len(path)-1,2))
            clauses.append(c)
        if len(path)==2*k:return
        for a in adj[i]:
            if a not in path: walk(path+[a])
    for first in range(left):walk([first])
    clauses.extend(CardEnc.atmost([ids[i,left+j] for i,j in edges],limit,vpool=pool).clauses)
    with Solver(name='cadical195',bootstrap_with=clauses) as S:
        return S.solve()

def check(L,R,E,k,b):
    assert decide(L,R,E,k,b) and not decide(L,R,E,k,b-1),(L,R,E,k,b)

def attach(L,R,E,d):
    u,v=L,R
    added=list(E)
    for x in range(L):
        current=x
        for _ in range(d):
            added.extend([(current,v),(u,v)])
            current=u
            u+=1
            v+=1
    return u,v,added

def direct(n,m,edges):
    # Independent definition, direct comparisons with all matchings one larger.
    groups=[[] for _ in range(min(n,m)+2)]
    for r in range(min(n,m)+1):
        for e in combinations(edges,r):
            if len(set(x for x,y in e))==r==len(set(y for x,y in e)):groups[r].append(set(e))
    return [next(r for r,g in enumerate(groups[:-1])
                 if any(all(len(h-m)>j for h in groups[r+1]) for m in g)) for j in (1,2,3)]

def packing(n,E):
    masks=[1<<i for i in range(n)]
    for u,v in E:
        masks[u]|=1<<v
        masks[v]|=1<<u
    def possible(vs):
        seen=0
        for v in vs:
            if masks[v]&seen:return False
            seen|=masks[v]
        return True
    return next(s for s in range(n,-1,-1) if any(possible(S) for S in combinations(range(n),s)))

def incidence(n,E,ks):
    p=packing(n,E)
    m=len(E)
    inc=[(i,x) for i,pair in enumerate(E) for x in pair]
    for k in ks:
        check(*attach(m,n,inc,k-1),k,n-p+(k-1)*m)
    return p

def main():
    assert __debug__
    c=0
    for L in range(1,4):
        for R in range(1,4):
            for mask in range(1<<(L*R)):
                E=[divmod(i,R) for i in range(L*R) if (mask>>i)&1]
                for j,b in enumerate(direct(L,R,E),1):
                    for d in (1,2,3):
                        check(*attach(L,R,E,d),j+d,b+d*L)
                        c+=1
    print('Arbitrary bipartite graphs, threshold tests:',c,flush=True)
    c=0
    for n in range(1,6):
        all_edges=list(combinations(range(n),2))
        for mask in range(1<<len(all_edges)):
            E=[e for i,e in enumerate(all_edges) if (mask>>i)&1]
            incidence(n,E,(1,2,3))
            c+=1
    print('Incidence graphs:',c,'input graphs,',3*c,'threshold tests',flush=True)
    for name,n,edges in [
        ('K4',4,list(combinations(range(4),2))),
        ('triangular prism',6,[(i,i+3) for i in range(3)]+[(j+i,j+(i+1)%3) for j in [0,3] for i in range(3)]),
        ('cube',8,[(i,j) for i,j in combinations(range(8),2) if (i^j).bit_count()==1]),
        ('K3,3',6,[(i,j) for i in range(3) for j in range(3,6)])]:
        p=incidence(n,edges,(1,2,3,4))
        print(name,'packing number',p,'k=1 to 4 passed',flush=True)
if __name__=='__main__':main()
