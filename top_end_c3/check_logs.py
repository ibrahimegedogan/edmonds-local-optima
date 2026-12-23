"""Consistency checks on saved runs. Does not certify SAT UNSAT derivations."""
import sys, ast, re
from pathlib import Path
from collections import Counter
from itertools import combinations
from common import HERE, saved, edge, nodes, perfect, nx, maximum_score, normal

def lines(name):
    L=(HERE/(name+'.log')).read_text().splitlines()
    assert L and L[-1]=='PASS' and all('Traceback' not in l for l in L),name
    return L[:-1]

def check_anatomy():
    data=lines('anatomy')
    for j,(name,g,W) in enumerate(list(saved())[1:]):
        start=next(i for i,s in enumerate(data) if s.startswith('brick '+name+' '))
        end=next((i for i in range(start+1,len(data)) if data[i].startswith('brick ')),len(data))
        Z=data[start:end]
        def rows(prefix):
            return [x[len(prefix):] for x in Z if x.startswith(prefix)]
        Fs=[set(ast.literal_eval(x[x.index('['):x.index(' score')])) for x in rows('F ')]
        assert len(Fs)==[25,28,23][j]
        assert set(map(frozenset,Fs))==set(perfect(g,set(g)))
        assert sum(len(F&W)==2 for F in Fs)==[10,11,8][j]
        y=ast.literal_eval(rows('2y ')[0])
        cuts=[]
        for r in rows('shore '):
            Q,b=r.split(' 2z ')
            S=set(ast.literal_eval(Q))
            t,H=b.split(' (cross,score) ')
            t=int(t)
            cuts.append((S,t))
            assert len(S)%2==1 and 3<=len(S)<=len(g)-3
            cross=lambda F:sum(len(S&set(e))==1 for e in F)
            assert cross(W)==0
            assert sorted(Counter((cross(F),len(F&W)) for F in Fs).items())==ast.literal_eval(H)
            assert all(t*(cross(F)-1)<=4-2*len(F&W) for F in Fs)
        assert sum(y)-sum(t for _,t in cuts)==4
        for a,b in g.edges:
            assert y[a]+y[b]>=2*(edge(a,b) in W)+sum(t for S,t in cuts if (a in S)!=(b in S))
        val,cert=ast.literal_eval(rows('Pfaffian ')[0])
        assert val==(j==2)
        def inv(F):
            return sum(a<c<b<d for a,b in F for c,d in F)%2
        if val:assert len({(inv(F)+len(set(cert)&F))%2 for F in Fs})==1
        else:
            assert len(cert)%2==0 and sum(inv(Fs[i]) for i in cert)%2
            assert all(not sum(e in Fs[i] for i in cert)%2 for e in set.union(*Fs))
        assert len(ast.literal_eval(rows('vertex cuts 3 ')[0]))==[9,12,17][j]
        assert len(ast.literal_eval(rows('edge cuts 3 ')[0]))==[4,6,7][j]
        assert rows('edge cuts 2 ')==rows('vertex cuts 2 ')==['[]']
        assert len(rows('minor K33 '))==2 and all('None' not in x for x in rows('minor K33 '))
        assert len(rows('minor Petersen '))==2 and all(x.endswith('None') for x in rows('minor Petersen '))
        ears=ast.literal_eval(rows('ears ')[0])
        assert sum(len(group)==2 for group in ears)==1
        assert {edge(a,b) for group in ears for path in group for a,b in zip(path,path[1:])}==set.union(*Fs)
    print('anatomy OK')

def check_cases():
    atlas=lines('atlas')
    assert "'graphs': 1253, 'matchings': 57978, 'tests': 3528, 'extra': 142" in atlas[-1]
    assert "'decomposition': 2283" in atlas[-1]
    total=yes=0
    for name,count,wins in [('baseline',190,141),('large',43,25),('adversarial',73,53),('extensions',7,3)]:
        L=lines(name)
        cases=[x.split() for x in L if x.startswith('case ')]
        assert len(cases)==count and sum(int(x[6]) for x in cases)==wins
        for r in cases:
            N,M,n,c,y,x,z=map(int,r[2:9])
            assert N>=2*n and M>=n>=c>=1 and y in [0,1]
            assert min(x,z)>=y
        total+=count
        yes+=wins
        if name=='baseline':
            assert 'versions 3.12.14 3.7 1.9.dev27' in L
            assert sum(x[1].startswith('probe-') for x in cases)==45
            assert all(any(x[1]==k and int(x[5])==c and int(x[6])==(c>=3) for x in cases)
                       for k in ('6_2','7_2','8_2') for c in (2,3,4))
        if name=='adversarial':
            assert sum(x.startswith('direct ') and ' True ' in x for x in L)==4
            assert sum(x.startswith('vector-no ') and "'multi':" in x for x in L)==3
            assert sum(x[1].startswith('planar-') for x in cases)==3
            assert sum(x.startswith('tower ') for x in L)==5
        if name=='extensions':
            assert sum(x.startswith('local ') and ' True ' in x for x in L)==6
            assert sum(x.startswith('long-vector ') for x in L)==3
            assert "'states': 15" in L[-1] and "'multi': 21" in L[-1]
    assert (total,yes)==(313,222)
    print('atlas 1253 comparisons',total,'YES',yes,'NO',total-yes)
    L=lines('variable')
    assert len(L)==90
    tally=Counter()
    for row in L:
        _,a,p,brick,got,order,size,A=row.split(maxsplit=7)
        a,p,brick,got=map(int,(a,p,brick,got))
        A=ast.literal_eval(A)
        assert len(A)==a
        expected=any(sum(all(A[i][j] for i in I) for j in range(a))>=p for I in combinations(range(a),p))
        assert expected==bool(got)
        tally[brick,got]+=1
    assert tally=={(0,0):22,(1,0):22,(0,1):23,(1,1):23}
    print('variable',dict(tally))

def check_structural():
    L=lines('families')
    assert [int(s.split()[2]) for s in L if s.startswith('strip ')]==[12,14,16,18,20,22,24,26,30,40,50]
    assert sum(x.startswith('sharp ') for x in L)==3
    L=lines('planar')
    assert [x.split()[0] for x in L]==['FOUND']*3+['LIMIT']*4
    for row in L:
        if row.startswith('FOUND'):
            g=nx.Graph(ast.literal_eval(row[row.index('['):]))
            assert nx.check_planarity(g)[0] and maximum_score(g,normal(len(g)//2,2))==2
        else:assert sum(ast.literal_eval(row[row.index('{'):]).values())==400
    L=lines('breakers')
    for engine in ('Cadical195','Glucose4'):
        R=[x for x in L if engine in x]
        assert len(R)==29
        assert sum(x.startswith('degree-search') and ' UNSAT ' in x for x in R)==6
        assert sum(x.startswith('project ') and x.endswith(' UNSAT') for x in R)==9
        for k,a in [(1,5),(2,8)]:
            assert f'assignment {engine} {k} {a} SAT' in R
            assert f'assignment {engine} {k} {a+1} UNSAT' in R
            assert f'class-graph {engine} {a} {k} SAT' in R
            assert f'class-graph {engine} {a+1} {k} UNSAT' in R
        assert f'arithmetic {engine} B 48 L 3000 upper 726 interface 9000072' in R
        assert f'window {engine} True UNSAT' in R and f'window {engine} False SAT' in R
        for p in (3,5):assert f'cone-search {engine} {p} {5*p+2} LIMIT 40' in R
        assert any(x.startswith(f'cone-search {engine} 1 7 UNSAT ') for x in R)
    print('families and bounds OK. Direct cone 17,27 and planar 16,18,20,22 limited.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    with (HERE/'check.log').open('w',buffering=1) as out:
        old=sys.stdout
        sys.stdout=out
        check_anatomy()
        check_cases()
        check_structural()
        print('PASS')
        sys.stdout=old
    print((HERE/'check.log').read_text(),end='')
