"""Adversarial checks independent of the frontier code and its graph builder.
Needs python-sat and SciPy, Python >=3.10. Run without -O.
"""
from itertools import combinations
from pathlib import Path
import csv, sys
import numpy as np
from scipy.optimize import linear_sum_assignment
here=Path(__file__).resolve().parent
tmp=here.parents[2]/"tmp/matching_test/packages"
if tmp.exists(): sys.path.insert(0,str(tmp))
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType

def template(h,p,k,s):
    """Row order x, X groups, P, remaining high, low. Columns C, Q, other high, low, y.
    Entries -1 represent unknown *available* edges, the complement of the source.
    Unlike the original builder, derive the high-group size directly from h and s.
    """
    d=k-3
    n=2*h+k*s
    q=p+s-1
    t=h+s-1
    high=h+2*s
    b=1+d*s
    a=b+high
    G=np.zeros((n,n),dtype=np.int8)
    for j in range(d):
        lo=0 if j==0 else (j-1)*s+1
        G[lo:,j*s:(j+1)*s]=1
    G[max(0,b-s):b,b-1:b-1+q]=1
    G[b:,b-1:a-1]=1
    G[b:a,b-1:n-1]=1
    G[b:b+q,-1]=1
    G[a:a+h,a-1:a-1+h]=-1
    assert n==a+t and d>=0 and 1<=p<=h
    return G,b,a,q

def query(h,p,k,s,attack,ordered=True,permute_source=True):
    G,b,a,q=template(h,p,k,s)
    n=len(G)
    # Free choice of every cell and of every matched edge, including endpoints.
    pool=IDPool()
    v=pool.id
    clauses=[]
    def exact(lits):
        clauses.extend(CardEnc.equals(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def at_least_two(lits):
        for x in lits: clauses.append([y for y in lits if y!=x])
    A=[[v(('one',i,j)) for j in range(h)] for i in range(h)]
    if attack in ('false_positive','weak_limit'):
        for rows in combinations(range(h),p):
            for cols in combinations(range(h),p):
                clauses.append([-A[i][j] for i in rows for j in cols])
    if attack=='free_internal' and k==3: raise ValueError('no internal column')
    cost={'false_positive':k, 'multiple':k-1, 'upper':k+1, 'weak_limit':k-1,
          'unrestricted':k,'free_internal':k-3,'wrong_hole':k,'cross_layer':k}[attack]
    red=[v(('rowfree',i)) for i in range(n)]
    blue=[v(('colfree',j)) for j in range(n)]
    clauses.append(red)
    if attack=='multiple': at_least_two(red)
    if attack=='free_internal':clauses.append(blue[:b-1])
    if attack=='wrong_hole':clauses.append(red[b:]+blue[:-1])
    E={(int(i),int(j)):v(('edge',int(i),int(j))) for i,j in zip(*np.nonzero(G))}
    if attack=='cross_layer':
        # Try to defeat the stronger conclusion. Require any mismatch of
        # exposed endpoints or of the private C-to-X blocks.
        clauses.append([-red[0],-blue[-1]]+
                       [e for (i,j),e in E.items() if j<b-1 and
                        (i==0 or i>=b or (i-1)//s!=j//s)])
    for i in range(n):exact([red[i]]+[E[i,j] for j in range(n) if (i,j) in E])
    for j in range(n):exact([blue[j]]+[E[i,j] for i in range(n) if (i,j) in E])
    # A forbidden cell cannot be matched. Force alternating reachability with
    # unit forward length and zero backward length. Keep individual variables
    # for every vertex. Do not preselect the two unmatched vertices.
    if ordered:
        # Sort mates in fixed twin classes (unmatched = n). Any inversion
        # can be exchanged to decrease the sum of squared index differences,
        # assigning every free vertex the dummy opposite index n.
        # Thus a joint minimum over permutations is sorted on both sides.
        groups=[(1+i*s,1+(i+1)*s) for i in range(k-3)]+[(b,b+q),(b+q,a),(a+h,n)]
        # For the symbolic matrix we can *also* independently permute
        # original rows and columns. This changes A, but leaves every
        # condition including the absence of a p-by-p biclique invariant.
        if permute_source:
            groups.append((a,a+h))
        for lo,hi in groups:
            for i in range(lo,hi-1):
                assert np.array_equal(G[i],G[i+1]) and (lo==a or -1 not in G[i])
                assert np.array_equal(G[:,i-1],G[:,i]) and (lo==a or -1 not in G[:,i])
                clauses.append([-red[i],red[i+1]])
                clauses.append([-blue[i-1],blue[i]])
                for u,w in combinations(range(n),2):
                    if (i,w) in E and (i+1,u) in E:
                        clauses.append([-E[i,w],-E[i+1,u]])
                    if (w,i-1) in E and (u,i) in E:
                        clauses.append([-E[w,i-1],-E[u,i]])
    R=[red]+[[v(('r',i,t)) for i in range(n)] for t in range(1,cost)]
    C=[[v(('c',j,t)) for j in range(n)] for t in range(cost)]
    for (i,j),edge in E.items():
        absent=[A[i-a][j-a+1]] if G[i,j]==-1 else []
        if absent: clauses.append([-edge,-absent[0]])
        for t in range(cost):
            clauses.append([-R[t][i],C[t][j]]+absent)
            if t+1<cost: clauses.append([-C[t][j],-edge,R[t+1][i]])
    for level in C:
        clauses.extend([[-y,-z] for y,z in zip(blue,level)])
    # Two solvers use the same formulation. SAT models are checked by
    # a second criterion: how many added edges does a size +1 solution cost?
    result=[]
    for backend in ['cadical195','glucose42']:
        with Solver(name=backend,bootstrap_with=clauses) as solver:
            sat=solver.solve()
            result.append(sat)
            if sat:
                model={x for x in solver.get_model() if x>0}
                graph=G.copy()
                for i in range(h):
                    for j in range(h):graph[i+a,j+a-1]=int(A[i][j] not in model)
                M=[(i,j) for (i,j),x in E.items() if x in model]
                assert len(set(i for i,j in M))==len(M)==len(set(j for i,j in M))<n
                assert all(graph[i,j]==1 for i,j in M)
                assert improvement(graph,M)>cost
                if attack in ('weak_limit','false_positive'):
                    assert not any(all(A[i][j] in model for i in rows for j in cols)
                                   for rows in combinations(range(h),p)
                                   for cols in combinations(range(h),p))
                if attack not in ('unrestricted','weak_limit'):
                    print('COUNTEREXAMPLE',backend,h,p,k,s,attack,M,graph.tolist(),flush=True)
                    raise AssertionError('counterexample')
    assert result[0]==result[1]
    assert result[0]==(attack in ('unrestricted','weak_limit')), (attack,h,p,k,s,result)
    return ('SAT' if sat else 'UNSAT',pool.top,len(clauses))

def improvement(graph,M):
    """Dummy rows/columns force exactly |M|+1 real edges in a full assignment."""
    n=len(graph)
    r=n-1-len(M)
    W=np.zeros((n+r,n+r))
    W[:n,:n]=np.where(graph,1,np.inf)
    W[n:,n:]=np.inf
    for i,j in M: W[i,j]=0
    i,j=linear_sum_assignment(W)
    return int(W[i,j].sum())

def lower(h,p,k,s):
    # A permitted edge deletion can never make the fixed witness cheaper.
    # Up to permutations these are the densest input and densest YES input
    # (in terms of the output edge set) for testing the two lower bounds.
    G,b,a,q=template(h,p,k,s)
    n=len(G)
    M=[(i,i-1) for i in range(1,b)]
    # Pair Q and P with the p planted indices AND all s-1 padding
    # indices first. Taking q consecutive low indices fails if p<h.
    order=[*range(p),*range(h,n-a),*range(p,h)]
    assert set(order[:q]) == set(range(p)) | set(range(h,n-a))
    for i,z in enumerate(order): M.extend([(a+z,b-1+i),(b+i,a-1+z)])
    M.extend((i,i-1) for i in range(b+n-a,a))
    assert len(set(i for i,j in M))==len(M)==len(set(j for i,j in M))==n-1
    assert all(G[i,j]==1 for i,j in M)
    G[G==-1]=1
    assert improvement(G,M)==k
    G[a:a+p,a-1:a-1+p]=0
    assert improvement(G,M)==k+1

def main():
    assert __debug__
    for h in range(1,9):
        for p in range(1,h+1):
            for k in [3,4,5,6,9,14]:
                for s in [2,3,8,16]:lower(h,p,k,s)
    print('1,728 fixed witness costs passed',flush=True)
    layers='--layers' in sys.argv
    permute='--fixed-source' not in sys.argv
    filename='layers.csv' if layers else ('symbolic_runs.csv' if permute else 'sat_runs.csv')
    with (here/filename).open('w',newline='',encoding='utf-8') as f:
        o=csv.writer(f)
        o.writerow(['h','p','k','s','test','both_solvers','variables','clauses'])
        tests=[(h,p,k,s) for h in range(1,5) for p in range(1,h+1) for k in [3,4,5,6] for s in [2,3]]
        tests += [(5,3,4,2),(5,4,5,2),(3,2,8,2),(2,2,5,5),(6,2,3,2)]
        for h,p,k,s in tests:
            attacks=('unrestricted','weak_limit','false_positive','upper','multiple','wrong_hole','free_internal')
            for attack in (('cross_layer',) if layers else attacks):
                if k==3 and attack=='free_internal':continue
                ans=query(h,p,k,s,attack,permute_source=permute)
                if h==1 and k<=4 and s==2:
                    assert ans[0]==query(h,p,k,s,attack,ordered=False)[0]
                o.writerow([h,p,k,s,attack,*ans])
                f.flush()
            print('ok',h,p,k,s,flush=True)
if __name__=='__main__':main()
