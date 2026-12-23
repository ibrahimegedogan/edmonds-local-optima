"""Direct b-coloring search on the unbalanced construction, no matching oracle.
Requires Python 3.10+ and python-sat. Run with assertions enabled.
"""
from itertools import combinations
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
loc=here.parents[2]/'tmp/matching_test/packages'
if loc.exists():sys.path.insert(0,str(loc))
from pysat.solvers import Solver
from pysat.formula import IDPool

def test(h,p,kind,ordered=False):
    # Order x, data rows, universal rows. Q, data columns, D.
    pool=IDPool()
    v=pool.id
    R=range(2*h+1)
    C=range(2*h+p)
    A=[[v(('A',i,j)) for j in range(h)] for i in range(h)]
    cnf=[]
    if kind=='false_positive':
        for I in combinations(range(h),p):
            for J in combinations(range(h),p):
                cnf.append([-A[i][j] for i in I for j in J])
    if kind=='planted':
        cnf.extend([[A[i][j]] for i in range(p) for j in range(p)])
    singleR=[v(('sr',i)) for i in R]
    singleC=[v(('sc',j)) for j in C]
    repR=[v(('br',i)) for i in R]
    repC=[v(('bc',j)) for j in C]
    # Exactly one color membership per vertex. Classes have one member
    # from each clique or are singletons. At least one row singleton
    # is equivalent to using more colors than the size of the larger clique.
    cnf.append(singleR)
    if kind=='other_row':cnf.append(singleR[1:])
    pairs={}
    for i in R:
        for j in C:
            if i==0 and j>=p: continue
            e=pairs[i,j]=v(('pair',i,j))
            adjacent=[A[i-1][j-p]] if 1<=i<=h and p<=j<p+h else []
            if adjacent:cnf.append([-e,-adjacent[0]])
            cnf.append([-e,repR[i],repC[j]])
            # A representative automatically sees every other class
            # meeting its own clique. Check opposite singletons directly.
            cnf.append([-repR[i],-singleC[j]]+adjacent)
            cnf.append([-repC[j],-singleR[i]]+adjacent)
    def one(opts):
        cnf.append(opts)
        cnf.extend([[-a,-b] for a,b in combinations(opts,2)])
    for i in R:
        one([singleR[i]]+[pairs[i,j] for j in C if (i,j) in pairs])
        cnf.append([-singleR[i],repR[i]])
    for j in C:
        one([singleC[j]]+[pairs[i,j] for i in R if (i,j) in pairs])
        cnf.append([-singleC[j],repC[j]])
    if ordered:
        # Only use literal twins. Sort paired vertices by their mate,
        # treating a singleton as paired to a dummy after all real vertices.
        # A common minimum of the sum of squared pair index differences
        # (including the dummies) satisfies both row and column orders.
        for i in range(h+1,2*h):
            cnf.append([-singleR[i],singleR[i+1]])
            for a,b in combinations(C,2):
                cnf.append([-pairs[i,b],-pairs[i+1,a]])
        for j in [*range(p-1),*range(p+h,p+2*h-1)]:
            cnf.append([-singleC[j],singleC[j+1]])
            for a,b in combinations(R,2):
                if (b,j) in pairs and (a,j+1) in pairs:
                    cnf.append([-pairs[b,j],-pairs[a,j+1]])
    for backend in ['cadical195','glucose42']:
        with Solver(name=backend,bootstrap_with=cnf) as s:
            assert s.solve()==(kind=='planted'),(backend,h,p,kind)
            if kind=='planted':
                model=set(s.get_model())
                # Recover the actual color classes, verify all pairs and
                # representatives using adjacency in H, not the SAT variables.
                colors=[(i,) for i in R if singleR[i] in model]
                colors += [(j+len(R),) for j in C if singleC[j] in model]
                colors += [(i,j+len(R)) for (i,j),lit in pairs.items() if lit in model]
                def neighbors(u,w):
                    i,j=sorted((u,w))
                    if j<len(R) or i>=len(R):return u!=w
                    j-=len(R)
                    if i==0:return j>=p
                    return i<=h and p<=j<p+h and A[i-1][j-p] in model
                assert sorted(u for color in colors for u in color)==list(range(len(R)+len(C)))
                assert len(colors)==len(C)+1
                for color in colors:
                    assert not any(neighbors(u,w) for u,w in combinations(color,2))
                    assert any(all(any(neighbors(u,w) for w in D) for D in colors if D!=color) for u in color)

if __name__=='__main__':
    assert __debug__
    ordered='--ordered' in sys.argv
    for h in range(1,7 if ordered else 5):
        for p in range(1,h+1):
            for kind in ['planted','other_row','false_positive']:test(h,p,kind,ordered)
            print(h,p,'passed',flush=True)
