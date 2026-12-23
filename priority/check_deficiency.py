"""Check the unbalanced construction and the general XP test.
Run with Python 3.10+, NumPy and python-sat, with assertions enabled.
"""
from itertools import combinations, permutations
import numpy as np
from paths import check

def partitions(l,r):
    # Each of the two parts is a clique of the complement. Enumerate all
    # possible partitions, without assuming which pairs are independent.
    def extend(v,blocks):
        if v==l+r:
            yield blocks
            return
        yield from extend(v+1,blocks+[(v,)])
        for j in range(l):
            if len(blocks[j])==1:
                yield from extend(v+1,blocks[:j]+[blocks[j]+(v,)]+blocks[j+1:])
    yield from extend(l,[(i,) for i in range(l)])

def direct_and_xp(l,r):
    # Vectorize over all labeled incidence matrices. Compute both color
    # numbers from the definitions and test the algorithm for every gap.
    z=np.arange(1<<(l*r),dtype=np.uint32)
    G=((z[:,None,None]>>np.arange(l*r).reshape(l,r))&1).astype(bool)
    H=np.ones((len(z),l+r,l+r),dtype=bool)
    H[:,range(l+r),range(l+r)]=False
    H[:,:l,l:]=~G
    H[:,l:,:l]=~G.transpose(0,2,1)
    chi=np.full(len(z),l+r)
    chib=np.zeros(len(z),dtype=int)
    for blocks in partitions(l,r):
        proper=np.ones(len(z),dtype=bool)
        for C in blocks:
            if len(C)==2: proper &= ~H[:,C[0],C[1]]
        chi[proper]=np.minimum(chi[proper],len(blocks))
        valid=proper.copy()
        for C in blocks:
            good=np.zeros(len(z),dtype=bool)
            for v in C:
                sees_all=np.ones(len(z),dtype=bool)
                for D in blocks:
                    if C==D: continue
                    sees=H[:,v,D[0]].copy()
                    if len(D)==2: sees |= H[:,v,D[1]]
                    sees_all &= sees
                good |= sees_all
            valid &= good
        chib[valid]=np.maximum(chib[valid],len(blocks))
    # Compute the maximum size separately and the achievable strongly
    # maximal sizes using arbitrary unmatched sets on both sides.
    nu=np.zeros(len(z),dtype=int)
    possible=[]
    for m in range(min(l,r)+1):
        result=np.zeros(len(z),dtype=bool)
        for rows in combinations(range(l),m):
            X=sorted(set(range(l))-set(rows))
            nx=G[:,X,:].any(axis=1)
            for retained in combinations(range(r),m):
                Y=sorted(set(range(r))-set(retained))
                ny=G[:,:,Y].any(axis=2)
                eligible=~nx[:,Y].any(axis=1)
                for cols in permutations(retained):
                    present=G[:,rows,cols].all(axis=1)
                    nu[present]=m
                    result |= eligible & present & ~(ny[:,rows] & nx[:,cols]).any(axis=1)
        possible.append(result)
    assert (l+r-nu==chi).all()
    assert (chib>=chi).all()
    for m,found in enumerate(possible):
        ok=nu>=m
        # a = nu - m. The inequality means that size m itself is realizable.
        assert np.array_equal(found,ok & (chib>=chi+nu-m)), (l,r,m)
    return np.array([len(z),sum(2*nu!=l+r),int(nu.sum()),sum(chi<chib)])

def constructed(h,p,mask):
    # A different row/column order from the text. First the universal rows,
    # then data rows, and finally x. D, Q, and data columns in this order.
    n=2*h+1
    m=2*h+p
    edges=[(i,j) for i in range(n) for j in range(m)
           if (i<h or (i==n-1 and h<=j<h+p) or
               (h<=i<n-1 and (j<h+p or (mask>>((i-h)*h+j-h-p))&1==0)))]
    full=[(i,h+p+i) for i in range(h)]+[(h+i,i) for i in range(h)]+[(n-1,h)]
    assert set(full)<=set(edges)
    hit=any(all((mask>>(i*h+j))&1 for i in X for j in Y)
            for X in combinations(range(h),p) for Y in combinations(range(h),p))
    # Enforce every individual short-path prohibition without specifying any
    # unmatched vertices. Test the predicted minimum and one below it.
    check(n,m,edges,2,n-int(hit))
    return int(hit)

if __name__=='__main__':
    assert __debug__
    totals=sum(direct_and_xp(l,r) for l in range(1,5) for r in range(1,5))
    print('graphs, without perfect matching, positive gap tests, strict cases:',totals,flush=True)
    for h in range(1,4):
        for p in range(1,h+1):
            cnt=1<<(h*h)
            yes=sum(constructed(h,p,mask) for mask in range(cnt))
            print('h, p, instances, YES, NO:', h,p,cnt,yes,cnt-yes,flush=True)
