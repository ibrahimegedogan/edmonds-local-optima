"""Class checks for all symbolic sign choices plus raw SAT on one larger plane."""
from itertools import product
from collections import Counter
from audit_sparse import facts
from guard4 import build
from verify_planes import plane
from common import Model
from pysat.solvers import Solver


def run():
    for n,C in [(1,[[1],[1]]),(2,[[1,2],[1],[2]]),(2,[[1,2]]*4)]:
        tally=Counter()
        for bits in product([1,-1],repeat=sum(map(len,C))):
            sig=iter(bits)
            signed=[[v*next(sig) for v in row] for row in C]
            L,R,E,*_=build(n,signed)
            t=facts(L,R,E)
            assert t[7] and t[3]==4 and t[-1]
            tally[t]+=1
        print('sign class counts',C,dict(tally),flush=True)
    for q in [4,5]:
        m=Model()
        m.witness(*plane(q),4)
        for name in ('cadical195','g4'):
            with Solver(name=name,bootstrap_with=m.cnf) as sol:
                sol.conf_budget(200000)
                result=sol.solve_limited()
                print('PG',q,'k4 raw unrestricted',name,sol.accum_stats()['conflicts'],
                      'UNSAT' if result is False else 'LIMIT' if result is None else 'SAT',flush=True)
                assert result is not True
    print('end of checks')


if __name__=='__main__':
    run()
