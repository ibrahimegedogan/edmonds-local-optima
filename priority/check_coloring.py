"""Cross-check page 7 by direct color classes and independent path-based SAT.
Run with Python 3.10+, NumPy and python-sat. No random sampling.
"""
from itertools import combinations, permutations
import numpy as np
from paths import check

def classes(n):
    # Each side induces a clique. Enumerate partitions up to color renaming.
    def generate(i, cells):
        if i == 2*n:
            yield cells
            return
        yield from generate(i+1, cells + [(i,)])
        for j in range(n):
            if len(cells[j])==1:
                yield from generate(i+1, cells[:j]+[cells[j]+(i,)]+cells[j+1:])
    yield from generate(n, [(j,) for j in range(n)])

def all_graphs(n):
    # For all 2^(n^2) labeled bipartite G simultaneously, evaluate the
    # b-vertex definition in H, the complement. No path test in this half.
    z=np.arange(1<<(n*n),dtype=np.uint32)
    G=((z[:,None,None] >> np.arange(n*n).reshape(n,n)) & 1).astype(bool)
    H=np.ones((len(G),2*n,2*n),dtype=bool)
    H[:,range(2*n),range(2*n)]=False
    H[:,:n,n:]=~G
    H[:,n:,:n]=~G.transpose(0,2,1)
    chromatic=np.full(len(G),2*n+1)
    spectrum=np.zeros((n+1,len(G)),dtype=bool)
    for cells in classes(n):
        proper=np.ones(len(G),dtype=bool)
        for C in cells:
            for i,j in combinations(C,2):
                proper &= ~H[:,i,j]
        chromatic[proper]=np.minimum(chromatic[proper],len(cells))
        ok=proper.copy()
        for C in cells:
            has_representative=np.zeros_like(ok)
            for v in C:
                sees_all=np.ones_like(ok)
                for D in cells:
                    if D==C:continue
                    sees=np.zeros_like(ok)
                    for u in D:sees |= H[:,v,u]
                    sees_all &= sees
                has_representative |= sees_all
            ok &= has_representative
        spectrum[len(cells)-n] |= ok
    # Enumerate exposed sets X,Y, then perfect matchings of the reduced
    # graph by permutations. Test each possible threshold, including t=n.
    V=set(range(n))
    pm=np.zeros(len(G),dtype=bool)
    for P in permutations(range(n)):
        pm |= G[:,range(n),P].all(axis=1)
    assert np.array_equal(pm,chromatic==n)
    for t in range(n+1):
        yes=np.zeros_like(pm)
        for X in combinations(range(n),t):
            rows=sorted(V-set(X))
            NX=G[:,X,:].any(axis=1)
            for Y in combinations(range(n),t):
                eligible=pm & ~NX[:,Y].any(axis=1)
                NY=G[:,:,Y].any(axis=2)
                for cols in permutations(V-set(Y)):
                    yes |= eligible & (G[:,rows,cols] &
                                        ~(NY[:,rows] & NX[:,cols])).all(axis=1)
        assert np.array_equal(yes,pm & spectrum[t]),(n,t,'exact')
        assert np.array_equal(yes,pm & spectrum[t:].any(axis=0)),(n,t,'at least')
    count=int(pm.sum())
    return count,n*count,int((pm & spectrum[1]).sum())

def reduction(h,mask):
    # Compute maximum balanced square size directly on the source.
    I=range(h)
    def has(r):
        return any(all((mask>>(i*h+j))&1 for i in rows for j in cols)
                   for rows in combinations(I,r) for cols in combinations(I,r))
    w=max(r for r in range(h+1) if has(r))
    # F has two universal blocks and a complemented h-square.
    q=2*h
    F=[(i,j) for i in range(q) for j in range(q)
       if i>=h or j>=h or not (mask>>(i*h+j))&1]
    B=F+[(i,q+i) for i in range(q)]+[(q+i,q+i) for i in range(q)]
    # Witness a perfect matching in both graphs, independent of mask.
    P={(i,(i+h)%q) for i in range(q)}
    assert P<=set(F) and P|{(i,i) for i in range(q,2*q)}<=set(B)
    # Forbid individual augmenting paths, check the predicted minimum and
    # one below. Counts one comparison per graph, not one per SAT call.
    check(q,q,F,1,q-w)
    check(2*q,2*q,B,2,2*q-w)

if __name__=='__main__':
    assert __debug__
    results=[all_graphs(n) for n in range(1,5)]
    print('n=1..4 (perfect complements, positive thresholds, strict inequality):', results,flush=True)
    print('Totals:',[sum(v) for v in zip(*results)],flush=True)
    for h in range(1,4):
        for mask in range(1<<(h*h)):reduction(h,mask)
        print('h=',h,'passing matrices:',1<<(h*h),flush=True)
