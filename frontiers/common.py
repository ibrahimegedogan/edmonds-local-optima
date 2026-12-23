"""Shared infrastructure. Left and right names live in separate namespaces."""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / '.deps'))
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver


class Model:
    """SAT matching plus one-sided implications for alternating reachability.

    Edge values are True or signed literals. There is NO preset free vertex.
    At every vertex the unmatched flag and all incident matching variables
    are an exactly-one choice. Reachability can be overestimated, never
    underestimated. A real witness extends using exact reachable sets.
    """
    def __init__(self):
        self.pool = IDPool()
        self.var = self.pool.id
        self.cnf = []

    def one(self, vs):
        self.cnf.append(vs)
        self.cnf.extend(CardEnc.atmost(vs, bound=1, vpool=self.pool).clauses)

    def witness(self, L, R, edges, k):
        assert len(L) == len(R) == len(set(L)) == len(set(R))
        X = {i: self.var(('freeL', i)) for i in L}
        Y = {j: self.var(('freeR', j)) for j in R}
        self.one(list(X.values()))
        self.one(list(Y.values()))
        rows, cols = {i: [X[i]] for i in L}, {j: [Y[j]] for j in R}
        M = {}
        for (i,j), lit in edges.items():
            z = M[i,j] = self.var(('m', i, j))
            rows[i].append(z)
            cols[j].append(z)
            if lit is not True:
                self.cnf.append([-z, lit])
        for vs in list(rows.values()) + list(cols.values()):
            self.one(vs)
        old = X
        for t in range(1, k+1):
            nxt = {i: self.var(('l',t,i)) for i in L}
            hit = {j: self.var(('r',t,j)) for j in R}
            for (i,j), lit in edges.items():
                self.cnf.append([-old[i], hit[j]] + ([] if lit is True else [-lit]))
                if t < k:
                    self.cnf.append([-hit[j], -M[i,j], nxt[i]])
            for j in R:
                self.cnf.append([-hit[j], -Y[j]])
            old = nxt
        self.X, self.Y, self.M = X, Y, M
        self.data = L, R, edges, k

    def solve(self, name, expected=None, solvers=('cadical195','g4'), show=False):
        results = []
        for engine in solvers:
            with Solver(name=engine, bootstrap_with=self.cnf) as sat:
                ok = sat.solve()
                results.append(ok)
                if ok:
                    v = set(sat.get_model())
                    if hasattr(self, 'data'):
                        L,R,E,k = self.data
                        G = [e for e,l in E.items() if l is True or l in v]
                        pairs = [e for e,l in self.M.items() if l in v]
                        x, y, cost = check_matching(L, R, G, pairs)
                        assert cost > k and self.X[x] in v and self.Y[y] in v
                        if show and len(results) == 1:
                            print(' recovered',x,y,'cost',cost,'M',pairs)
                    self.values = v
        print(name, self.pool.top,len(self.cnf),'/'.join(solvers),
              'SAT' if ok else 'UNSAT',flush=True)
        assert len(set(results)) == 1 and (expected is None or ok == expected)
        return ok


def check_matching(L, R, E, pairs):
    """Independent direct alternating BFS for concrete matchings."""
    assert set(pairs) <= set(E)
    mate = {j:i for i,j in pairs}
    assert len(mate) == len(set(mate.values())) == len(L)-1 == len(pairs)
    x, = set(L)-set(mate.values())
    y, = set(R)-set(mate)
    reached = {x}
    for cost in range(1,len(L)+1):
        seen = {j for i,j in E if i in reached}
        if y in seen:
            return x,y,cost
        reached.update(mate[j] for j in seen)
    return x,y,float('inf')


def graph(L,R,E):
    G = nx.Graph()
    G.add_nodes_from((0,i) for i in L)
    G.add_nodes_from((1,j) for j in R)
    G.add_edges_from(((0,i),(1,j)) for i,j in E)
    return G


def has_pm(G):
    return len(G)%2 == 0 and 2*len(nx.max_weight_matching(G,maxcardinality=True)) == len(G)
