"""Noncomplete large cases with explicitly exponential PM counts."""
from stress import *
def fib(k):
    x,y=0,1
    for _ in range(k):x,y=y,x+y
    return x
def main():
    assert __debug__
    for r in (10,15,21,25):
        for j in (0,1):
            g=nx.ladder_graph(r)
            if j:  # an even clique coupled by a single forbidden bridge
                g=nx.disjoint_union(g,nx.complete_graph(10))
                g.add_edge(0,2*r)
            count=fib(r+1)*(945 if j else 1)
            a,x=lazy(g,Cadical195)
            b,y=lazy(g,Glucose4)
            assert a==b==poly(g)==False
            print('ladder',r,j,len(g),count,x,y)
    print('PASS')
if __name__=='__main__':
    with open('large.log','w',buffering=1) as f:
        sys.stdout=f
        main()
        sys.stdout=sys.__stdout__
