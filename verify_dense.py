"""Exact audit of the dense construction. Standard library, Python 3.10+.

The radius solver uses all possible nested alternating-search frontiers.
It does not know the construction, k, the intended exposed pair, or the
biclique answer. Identical rows are interchangeable within a frontier.
"""
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def build(B, q0, k, s):
    """B[i] is a bitset of 1s among h columns, the unpadded input."""
    h = len(B)
    assert k >= 3 and s >= 2 and 1 <= q0 <= h and all(0 <= b < 1 << h for b in B)
    t, q, d = h+s-1, q0+s-1, k-3
    m = 2*t+s+1
    # Old ordinary columns, y, then blocks C_1 through C_d.
    old = (1 << m)-1
    special = 1 << m
    high = ((1 << q)-1) << t
    low = (1 << t)-1
    all_c = ((1 << (d*s))-1) << (m+1)
    G = []
    for i in range(m):
        forbidden = (B[i] | (low ^ ((1 << h)-1))) if i < h else (low if i < t else 0)
        G.append((old ^ forbidden) | (special if high >> i & 1 else 0) | all_c)
    for j in range(d+1):
        c = ((1 << (min(j+1,d)*s))-1) << (m+1)
        G.extend([c | (high if j == d else 0)] * (s if j else 1))
    assert len(G) == 2*h+k*s
    return tuple(G)


def biclique(B, q):
    return any(all(B[i] >> j & 1 for i in I for j in J)
               for I in combinations(range(len(B)), q)
               for J in combinations(range(len(B)), q))


def surplus(G):
    """Min |N(S)|-|S| over nonempty S missing some column, or n-1."""
    n = len(G)
    full = (1 << n)-1
    unions = {0}
    for row in set(G):
        unions |= {a | row for a in unions}
    return min([n-1] + [u.bit_count()-sum(row & ~u == 0 for row in G)
                         for u in unions if u != full and any(row & ~u == 0 for row in G)])


def solve(G, missing=1):
    """Maximize shortest augmentation length for the prescribed deficiency."""
    n = len(G)
    assert 1 <= missing <= n
    full = (1 << n)-1
    types, sizes = zip(*sorted(Counter(G).items(), key=lambda item: item[0].bit_count()))

    @lru_cache(None)
    def saturate(rows, cols, avoid=0, y=0):
        # Ordinary augmenting DFS, no dependency on the radius recurrence.
        owner = [-1]*n
        free = cols
        def visit(i):
            nonlocal seen, free
            options = types[i] & cols
            if types[i] & y:
                options &= ~avoid
            direct = options & free
            if direct:
                b = direct & -direct
                owner[b.bit_length()-1] = i
                free ^= b
                return True
            for j in bits(options & ~seen):
                if seen >> j & 1:
                    continue
                seen |= 1 << j
                if owner[j] < 0 or visit(owner[j]):
                    owner[j] = i
                    return True
            return False
        for i, count in enumerate(rows):
            for _ in range(count):
                seen = 0
                if not visit(i):
                    return False
        return True

    def choices(room, need, i=0):
        if i == len(room):
            if not need:
                yield ()
            return
        for a in range(max(0, need-sum(room[i+1:])), min(room[i], need)+1):
            for tail in choices(room, need-a, i+1):
                yield (a,) + tail

    @lru_cache(None)
    def search(rows, used, y):
        # All previously seen columns are matched onto reached rows except x.
        # A further round is possible iff the new columns can be matched to
        # fresh rows, with all leftover rows saturable by leftover columns.
        reach = 0
        for t, a in zip(types, rows):
            if a:
                reach |= t
        assert used & ~reach == 0 and sum(rows) == used.bit_count()+missing
        if reach & y:
            return 1
        delta = reach ^ used
        assert delta
        remaining = tuple(b-a for b, a in zip(sizes, rows))
        # Each call has a feasible completion missing y. We get at least
        # two steps. To improve, none of the added rows may see y yet.
        # Test this by forbidding assignment of a y-neighbor to delta.
        if not saturate(remaining, full ^ used ^ y, delta, y):
            return 2
        best = 3
        # For four or more steps, the *following* frontier also has to
        # avoid every neighbor of y, so its columns need enough mates.
        capacity = n - missing - sum(r for r,t in zip(sizes,types) if t & y)
        eligible = tuple(0 if t & y or (reach|t).bit_count() > capacity else r
                         for r,t in zip(remaining,types))
        for add in choices(eligible, delta.bit_count()):
            nex = reach
            for a,t in zip(add,types):
                if a:
                    nex |= t
            if nex.bit_count() > capacity:
                continue
            rest = tuple(a-b for a, b in zip(remaining, add))
            if saturate(add, delta) and saturate(rest, full ^ reach ^ y):
                enlarged = tuple(a+b for a, b in zip(rows, add))
                best = max(best, 1 + search(enlarged, reach, y))
        return best

    assert saturate(sizes, full)
    cols = {}
    for j in range(n):
        cols.setdefault(tuple(bool(t & (1 << j)) for t in types),[]).append(1 << j)
    holes = [sum(sum(group[:v]) for group,v in zip(cols.values(),counts))
             for counts in choices(tuple(map(len,cols.values())), missing)]
    result = 1
    for start in choices(sizes, missing):
        rest = tuple(a-b for a,b in zip(sizes,start))
        for y in holes:
            if not any(a and t & y for a,t in zip(start,types)) and saturate(rest, full ^ y):
                result = max(result,search(start,0,y))
    search.cache_clear()
    saturate.cache_clear()
    return result


def compare_small():
    # Independent definition via all perfect and all near-perfect matchings.
    from check_extension import matchings, radius
    count = 0
    for n in range(1, 5):
        for mask in range(1 << (n*n)):
            G = tuple((mask >> (i*n)) & ((1 << n)-1) for i in range(n))
            rows = [list(bits(row)) for row in G]
            if not next(matchings(rows), 0):
                continue
            r = radius(rows)
            a = surplus(G)
            assert solve(G) == r and r <= (n+a)//(a+1), (G, r, a)
            count += 1
    print("Exact radius and expansion bound on all small inputs:", count, flush=True)


def check_batch(inputs, k, s, label):
    counts = Counter()
    worst_two = 0
    for B, q in inputs:
        G = build(B, q, k, s)
        target = k+int(biclique(B, q))
        r, a = solve(G), surplus(G)
        assert r == target and a >= s-1 and r <= (len(G)+a)//(a+1), (B,q,k,s,r,a,target)
        r2 = solve(G,2)
        assert r2 <= k-1, (B,q,k,s,r2)
        worst_two = max(r2,worst_two)
        counts[r] += 1
    row = (label, len(B), k, s, len(G), worst_two, counts[k], counts[k+1])
    print(*row, flush=True)
    return row


def main():
    compare_small()
    audit = []
    for h in range(1,4):
        inputs = list(product(product(range(1 << h), repeat=h), range(1,h+1)))
        for k in (3,4,5,6):
            for s in ((2,3) if h < 3 else (2,)):
                audit.append(check_batch(inputs, k, s, "exhaustive"))
    rng = Random(1903)
    for h,s in [(4,4),(5,3),(3,12)]:
        inputs = [(tuple(rng.randrange(1 << h) for _ in range(h)), rng.randint(1,h))
                  for _ in range(12)]
        for k in (3,4,5):
            audit.append(check_batch(inputs, k, s, "seed1903"))
    with (HERE / "dense_checks.csv").open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f)
        out.writerow(["set","h","k","s","n_per_side","max_cost_two_missing","radius_k","radius_k_plus_one"])
        out.writerows(audit)
    print("Construction tests:", sum(a+b for *_,a,b in audit))


if __name__ == "__main__":
    main()
