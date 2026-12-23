"""Check the gap calculations for earlier reductions. Python standard library."""
from functools import lru_cache

def extrema(sides,edges):
    # Recursively enumerate all matchings and check short augmentations at leaves.
    n,m=sides
    N=[0]*n
    for i,j in edges:N[i]|=1<<j
    @lru_cache(None)
    def maxsize(i,available):
        if i==n:return 0
        return max([maxsize(i+1,available)]+
             [1+maxsize(i+1,available^(1<<j)) for j in range(m) if available&N[i]&(1<<j)])
    # For exact minima, only small instances of the gadgets are needed.
    upper=maxsize(0,(1<<m)-1)
    lower=[upper,upper]
    def visit(i,free_cols,pairs,exposed_neighbors):
        if i==n:
            if free_cols&exposed_neighbors:return
            lower[0]=min(lower[0],len(pairs))
            if all(not (b&exposed_neighbors and N[a]&free_cols) for a,b in pairs):
                lower[1]=min(lower[1],len(pairs))
            return
        visit(i+1,free_cols,pairs,exposed_neighbors|N[i])
        opts=free_cols&N[i]
        while opts:
            bit=opts&-opts
            opts-=bit
            visit(i+1,free_cols^bit,pairs+[(i,bit)],exposed_neighbors)
    visit(0,(1<<m)-1,[],0)
    return upper,*lower

def bonomo(n,m,edges):
    out=[]
    for k,(u,v) in enumerate(edges):
        L=n+4*k
        R=m+4*k
        # u-a1-a2-a3-a4 and v-b1-b2-b3-b4, plus a1-b1.
        out += [(u,R),(L,R),(L,R+1),(L+1,R+1),
                (L+2,v),(L+2,R+2),(L+3,R+2),(L+3,R+3),(L+2,R)]
    return (n+4*len(edges),m+4*len(edges)),out

def dean(q,sets):
    # Left vertices x, a, c. Right vertices y, b and three ports per set.
    E=[(i,i) for i in range(3*q)]
    for j,S in enumerate(sets):
        a=3*q+2*j
        c=a+1
        b=3*q+4*j
        E.extend([(a,b),(c,b)])
        for t,i in enumerate(S):
            E.extend([(c,b+t+1),(i,b+t+1)])
    return (3*q+2*len(sets),3*q+4*len(sets)),E

if __name__=='__main__':
    assert __debug__
    for e in [[],[(0,0)],[(0,0),(1,1)],[(0,0),(0,1)],[(0,0),(1,0)],[(0,0),(1,0),(1,1)]]:
        old=extrema((2,2),e)
        new=extrema(*bonomo(2,2,e))
        print('Bonomo',e, old, new,flush=True)
        assert new[0]==4*len(e) and new[2]==old[1]+3*len(e)
    for q,sets in [(1,[(0,1,2)]),(2,[(0,1,2)]),(2,[(0,1,2),(3,4,5)]),(2,[(0,1,2),(2,3,4)])]:
        v,_,b=extrema(*dean(q,sets))
        print('Dean',q,sets,v,b,flush=True)
        assert v==3*q+2*len(sets) and b<v
    # Distinguish b-perfection from equality on one graph.
    path=[(0,0),(1,0),(1,1),(2,1),(2,2)]
    extended=path+[(3,j) for j in range(4)]+[(i,3) for i in range(3)]
    assert extrema((3,3),path)[::2]==(3,2)
    assert extrema((4,4),extended)[::2]==(4,4)
    print('Equality is not hereditary on co-bipartite graphs.')
