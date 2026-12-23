"""Additional two-ended reachability checks. Neither endpoint is fixed."""
from common import Model
from verify_planes import plane
from pysat.solvers import Solver



def dual(q):
    L,R,E=plane(q)
    m=Model()
    m.witness(L,R,E,4)
    A={i:m.var(('fromY',i)) for i in L}
    U={j:m.var(('second',j)) for j in R}
    B={i:m.var(('back2',i)) for i in L}
    for (i,j),z in m.M.items():
        m.cnf.extend([[-m.Y[j],A[i]],[-A[i],-z,U[j]],[-U[j],B[i]],
                      [-B[i],-m.var(('l',2,i))],[-B[i],-m.X[i]]])
    for name in ('cadical195','g4'):
        with Solver(name=name,bootstrap_with=m.cnf) as sol:
            sol.conf_budget(3000000)
            ans=sol.solve_limited()
            print(q,'raw dual',name,
                  sol.accum_stats()['conflicts'],'UNSAT' if ans is False else 'LIMIT' if ans is None else 'SAT',flush=True)
            assert ans is not True
            assert ans is False


if __name__=='__main__':
    dual(5)
