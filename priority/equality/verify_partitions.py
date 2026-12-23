"""Independent b-coloring check. Python 3.10+ standard library only.

No augmenting paths, planted holes, matching numbers, SAT clauses, or
imports from the other tests. Each integer bit represents one binary board.
"""
from itertools import combinations
from functools import lru_cache
import csv
from pathlib import Path

def boards(h):
    # Index every h-square in row-major order. Bit z means matrix number z.
    count=1<<(h*h)
    full=(1<<count)-1
    planes=[]
    for j in range(h*h):
        width=1<<j
        planes.append((full//((1<<(2*width))-1))*(((1<<width)-1)<<width))
    return full,planes

def common(values,full):
    ans=full
    for v in values:
        ans &= v
        if not ans:break
    return ans

def source(h,p,F,A):
    # Enumerate candidate rows. For each, count columns common to all
    # selected rows with a bit-parallel at-least-j recurrence.
    yes=0
    for chosen in combinations(range(h),p):
        at_least=[F]+[0]*p
        for j in range(h):
            good=common((A[h*i+j] for i in chosen),F)
            for k in range(p,0,-1):
                at_least[k]|=good & at_least[k-1]
        yes|=at_least[p]
    return yes

def graph(h,p,F,A):
    # Build H directly as two cliques. Store cross-clique ADJACENCY only.
    # Left: h empty cross-neighborhoods, h data vertices, one special x.
    # Right: h D, h B, p Q. All pairs inside each side are adjacent.
    return [[0]*(2*h+p) for _ in range(h)]+[
        [0]*h+A[i*h:(i+1)*h]+[0]*p for i in range(h)]+[[F]*(2*h)+[0]*p]

def spectrum(H,F):
    # A proper color class is a singleton or one vertex from each side.
    # Enumerate ALL singleton sets, using no structural property of x,Q,D.
    L=tuple(range(len(H)))
    R=tuple(range(len(H[0])))
    feasible=[0]*(len(L)+1)
    trials=0
    for a in range(len(L)+1):
        b=len(R)-len(L)+a
        for X in combinations(L,a):
            U=[i for i in L if i not in X]
            # A representative already sees every other class meeting
            # its own clique. Only opposite singleton colors remain.
            right=[common((H[i][j] for i in X),F) for j in R]
            for Y in combinations(R,b):
                trials+=1
                valid=common((right[j] for j in Y),F)
                if valid==0:continue
                V=[j for j in R if j not in Y]
                left=[common((H[i][j] for j in Y),F) for i in U]
                allow=[[valid & ~H[i][j] & (left[k]|right[j]) for j in V]
                       for k,i in enumerate(U)]
                # Boolean permanent of the admissible two-vertex colors,
                # computed simultaneously over all matrices. No greedy
                # choice of a representative or guessed pairing.
                allow.sort(key=lambda row:sum(bool(x) for x in row))
                @lru_cache(None)
                def partition(remaining):
                    if not remaining:return valid
                    k=len(V)-remaining.bit_count()
                    ok=0
                    for j,c in enumerate(allow[k]):
                        if c and (remaining>>j)&1:
                            ok|=c & partition(remaining^(1<<j))
                            if ok==valid:break
                    return ok
                feasible[a]|=partition((1<<len(V))-1)
                partition.cache_clear()
    return feasible,trials

def run():
    assert __debug__
    report=[['h','p','boards','gap_zero','gap_one','gap_above_one','singleton_set_pairs']]
    for h in range(1,5):
        F,A=boards(h)
        for p in range(1,h+1):
            expected=source(h,p,F,A)
            # Check the bit-plane placement and the source computation
            # using a scalar row-intersection routine on each matrix.
            for z in range(1<<(h*h)):
                rows=[(z>>(i*h))&((1<<h)-1) for i in range(h)]
                hit=any(common(I,(1<<h)-1).bit_count()>=p for I in combinations(rows,p))
                assert hit==bool((expected>>z)&1),(h,p,z)
            H=graph(h,p,F,A)
            # Test the degree bound independently from its row-count formula.
            M=len(H[0])
            for z in range(1<<(h*h)):
                row_degree=[len(H)-1+sum((a>>z)&1 for a in line) for line in H]
                col_degree=[M-1+sum((a>>z)&1 for a in line) for line in zip(*H)]
                deg=sorted(row_degree+col_degree,reverse=True)
                m=sum(d>=i for i,d in enumerate(deg))
                count=sum(((z>>(i*h))&((1<<h)-1)).bit_count()>=p for i in range(h))
                assert m==M+int(count>=p) and max(deg)>m-1,(h,p,z)
            actual,trials=spectrum(H,F)
            assert actual==[F,expected]+[0]*(len(H)-1),(h,p)
            report.append([h,p,F.bit_count(),(F^expected).bit_count(),actual[1].bit_count(),0,trials])
            print(report[-1],flush=True)
    # Deliberately break two different gadget conditions. Each should
    # falsely produce a strict b-coloring on a NO instance.
    F,A=boards(2)
    H=graph(2,2,F,A)
    z=0b0011   # One all-ones row, no 2-square.
    assert not source(2,2,F,A)&(1<<z)
    H[-1][-1]=F   # Permit adjacency x--Q2 in H.
    assert spectrum(H,F)[0][1]&(1<<z)
    H=graph(2,2,F,A)
    z=0b0101   # One all-ones column, no 2-square.
    for i in (2,3):H[i][1]=F  # Make one D adjacent to all data in H.
    assert not source(2,2,F,A)&(1<<z)
    assert spectrum(H,F)[0][1]&(1<<z)
    print('Both deliberately damaged graphs produced false positives.')
    with Path(__file__).with_name('partitions.csv').open('w',newline='',encoding='utf8') as f:
        csv.writer(f).writerows(report)
if __name__=='__main__':run()
