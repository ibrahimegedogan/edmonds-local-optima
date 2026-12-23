"""Exhaustively check the radius shift on small bipartite graphs.

Run with Python 3.10+. Directly compare near-perfect matchings to every
perfect matching, without using alternating paths or the shift formula.
"""

from itertools import permutations


def matchings(rows, skip=None):
    """Encode one matching per integer, using one bit per possible edge."""
    n = len(rows)
    order = sorted((i for i in range(n) if i != skip), key=lambda i: len(rows[i]))

    def visit(pos, used, edges):
        if pos == len(order):
            yield edges
            return
        i = order[pos]
        for j in rows[i]:
            if not used & (1 << j):
                yield from visit(pos + 1, used | (1 << j), edges | (1 << (i*n + j)))

    yield from visit(0, 0, 0)


def radius(rows):
    full = list(matchings(rows))
    assert full
    return max(min((p & ~m).bit_count() for p in full)
               for skip in range(len(rows)) for m in matchings(rows, skip))


def extend(rows):
    n = len(rows)
    return [row + [n+i] for i, row in enumerate(rows)] + [[n+i] for i in range(n)]


def check(n):
    perfect = [sum(1 << (i*n+j) for i, j in enumerate(p))
               for p in permutations(range(n))]
    count = 0
    for mask in range(1 << (n*n)):
        if not any(mask & p == p for p in perfect):
            continue
        rows = [[j for j in range(n) if mask & (1 << (i*n+j))] for i in range(n)]
        r = radius(rows)
        s = radius(extend(rows))
        if s != r + 1:
            raise AssertionError((rows, r, s))
        count += 1
    print(f"n={n}: {count} graphs passed", flush=True)
    return count


if __name__ == "__main__":
    print(f"Total: {sum(check(n) for n in range(1, 5))}")
