"""Test the unrestricted minimum-size identity without any perfect-matching assumption."""
from check_extension import extend


def minima(rows, ncols, kmax):
    by_size = [[] for _ in range(len(rows)+2)]
    def visit(i, used, edges):
        if i == len(rows):
            by_size[used.bit_count()].append(edges)
            return
        visit(i+1, used, edges)
        for j in rows[i]:
            if not (used >> j & 1):
                visit(i+1, used | (1 << j), edges | (1 << (i*ncols+j)))
    visit(0,0,0)
    answer = []
    for k in range(1,kmax+1):
        # For each candidate, directly test all exchanges of net size one.
        answer.append(next(i for i,group in enumerate(by_size[:-1])
                           if any(all((p & ~m).bit_count() > k for p in by_size[i+1])
                                  for m in group)))
    return answer


def main():
    count = 0
    for a in (1,2,3):
        for b in (1,2,3):
            for mask in range(1 << (a*b)):
                g = [[j for j in range(b) if mask >> (i*b+j) & 1] for i in range(a)]
                h = (extend(g) if a == b else
                     [row+[b+i] for i,row in enumerate(g)] + [[b+i] for i in range(a)])
                old, new = minima(g,b,3), minima(h,a+b,4)
                assert [m+a for m in old] == new[1:], (a,b,g,old,new)
                count += 1
    print(count,"graphs,",count*3,"minimum-size identities passed")


if __name__ == "__main__":
    main()
