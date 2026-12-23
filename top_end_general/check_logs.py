"""Read the verification record, without rerunning the baseline experiments.
Run with python -B check_logs.py in this directory. A failed assertion is fatal.
"""
import ast
import csv
import re
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
from crosscheck import (cases,bricks,port,nx,mm,maximum_score,nodes,edge)
from structure import without
from verify import isbrick
from large import fib
from stress import corpus

def read(name,passed=True):
    lines=Path(name+'.log').read_text(encoding='utf-8-sig').splitlines()
    assert lines and all('Traceback' not in l and 'AssertionError' not in l for l in lines)
    if passed:assert lines.count('PASS')==1 and (lines[-1]=='PASS' or name=='sat' and lines[-2]=='PASS')
    return lines

def payload(L,tag):
    x,=[line[len(tag):] for line in L if line.startswith(tag)]
    return ast.literal_eval(x)

def baseline():
    v=read('verify')
    assert len(v)==5 and v[3]=='exposure bound 57580'
    for i,n,graphs,checks,total,roots,pos in [(1,'atlas',1253,3528,57978,1868,2253),(2,'extra',50,201,9224,0,122)]:
        assert v[i].startswith(n+' ')
        counts,classes,stats=map(ast.literal_eval,re.findall(r'\{[^}]*\}',v[i]))
        assert (counts['graphs'],counts['checks'],counts['matchings'],counts.get('roots',0),counts['positive'])==(graphs,checks,total,roots,pos)
        assert stats['expanded']>0 and classes['exact']>0
    timing=read('timing',False)
    assert len(timing)==18
    for t,row in enumerate(timing,3):
        assert row.startswith(str(t)+' True Counter(')
        assert ast.literal_eval(row.split('Counter(')[1][:-1])['largest']==2*t-1
    probes=read('probe',False)
    assert [s.split()[:4] for s in probes if s.startswith('probe ')]==[['probe',str(i),'3000',str(i+50)] for i in range(4,9)]
    assert sum(s.startswith('example ') for s in probes)==45
    for s in probes:
        if s.startswith('example '):
            data,tail=s.split(' other ')
            other,full=tail.split(' max ')
            n=int(s.split()[2])
            E=set(ast.literal_eval(data[data.index('['):]))
            W=set(ast.literal_eval(other))
            assert W<=E and len(W)==n-2 and len(nodes(W))==2*n-4
            F=ast.literal_eval(full)
            assert F and all(set(f)<=E and len(f)==n and len(nodes(f))==2*n for f in F)
    brick=read('brick')
    rows={(int(x[0]),int(x[1])):x[3] for x in (s.split() for s in brick[:-1])}
    assert len(brick)==11 and rows=={**{(n,1):'EXHAUSTED' for n in range(5,9)},(4,1):'FOUND',
                                      **{(n,2):'FOUND' for n in (6,7,8)},(9,1):'LIMIT',(9,2):'LIMIT'}
    for _,label,g in bricks():
        n,h=map(int,label.split('_'))
        W={(i,i+1) for i in range(1,2*(n-h)-1,2)}|{(i,i+1) for i in range(2*(n-h),2*n,2)}
        assert len(g)==2*n and isbrick(g) and all(g.has_edge(*e) for e in W)
        assert maximum_score(g,W)==h and (h==1 or max(dict(g.degree()).values())<=4)
    print('baseline OK: atlas 1253, extras 50, exposure 57580, probe 45, bricks 4 found / 4 exhausted / 2 limits')

def compare():
    sat=read('sat')
    rows=list(cases())
    assert len(rows)==182 and len(sat)==187
    counts=Counter()
    yes=[]
    for row,(k,l,g) in zip(sat[1:183],rows):
        group,label,N,m,n,p,ans,flags=row.split(' ')
        n=int(n)
        assert (k,l,len(g),g.number_of_edges(),len(mm(g)))==(group,label,int(N),int(m),n)
        assert int(p)>0 and len(ans)==min(3,n-1) and ans==''.join(sorted(ans)) and set(ans)<=set('01')
        if k=='flex':assert ans=='011' and int(p)==int(l)
        if l.startswith('padded'):assert ans=='001'
        counts.update(flags.split(','))
        counts.update(graphs=1,checks=len(ans),yes=ans.count('1'),no=ans.count('0'))
        counts[k]+=1
        yes.append(int(ans[1]) if len(ans)>1 else int(n>0))
    assert payload(sat,'per engine ')==dict(counts)
    assert (counts['yes'],counts['no'],counts['checks'])==(220,311,531)
    assert payload(sat,'structure ')['largest']==39
    assert sum(dict(payload(sat,'additional negative tests ')).values())==63
    rows+=list(bricks())+[('ports',str(i),port(i)) for i in [4,5,6]]
    yes+=[1,0,0,0,1,1,0]
    expected=[f'{k} {l} {len(g)} {a}' for (k,l,g),a in zip(rows,yes)]
    for name in ('two','poly'):
        L=read(name)
        assert payload(L,'atlas OK ')=={'atlas':1253,'atlasYES':1028}
        assert L[1:1+len(rows)]==expected
        assert len(L)==len(rows)+4+(name=='two')
        totals=payload(L,'checked ')
        assert totals=={'atlas':1253,'atlasYES':1028,'extra':50,'satYES':sum(yes),**dict(Counter(k for k,l,g in rows))}
        stats=payload(L,'stats ')
        assert stats['cuts']>0 and stats['defpart']>0 and stats['pockets']>0
        if name=='two':
            assert payload(L,'original discrepancies ')==[('probe','46'),('probe','47'),('probe','48'),('ports','4'),('ports','5')]
        else:assert stats['chain']>0 and stats['pair_queries']>0
    print('cross-check OK: 531 tests per engine, both corrected solvers on 1253 atlas + 189 listed graphs')

def investigations():
    a=read('audit')
    assert a[0]=='degree 4 attained on K6-e'
    for line in a[1:6]:
        head,raw=line.split(' W ')
        E=ast.literal_eval(head[head.index('['):])
        g=nx.Graph(E)
        w=ast.literal_eval(raw)
        assert len(w)==len(mm(g))-1 and len(nodes(w))==2*len(w) and set(w)<=set(E)
        assert maximum_score(g,set(w))==1
    assert [x.split()[:2] for x in a[1:6]]==[['counterexample','4'],['counterexample','5']]+[['probe',str(i)] for i in (46,47,48)]
    assert [int(x.split()[1]) for x in a if x.startswith('multi ')]==[6,10,14,20]
    assert 'kernel97 UNSAT' in a and 'cone25-count UNSAT' in a
    projs=[x for x in a if x.startswith('project ')]
    assert len(projs)==len(set(projs))==17 and all(x.endswith(' UNSAT') for x in projs)
    assert [x.split()[:4] for x in a if x.startswith(('slice ','degree 7','degree 8'))]==[
         [mode,str(n),str(h),'UNSAT'] for mode in ['slice','degree'] for n in [7,8] for h in [0,1]]
    assert any(x.startswith('cone 7 1 UNSAT') for x in a)
    assert [x for x in a if 'LIMIT' in x]==['cone 13 1 LIMIT 200']
    assert len(a)==40
    c=read('couple')
    assert c[:4]==['restoration 0 0 -> 1 2 costs 4 3','local 6_2 minima [2, 2, 1, 1]',
                  'local 7_2 minima [2, 2, 2, 1]','local 8_2 minima [2, 2, 2, 1]']
    data=[x.split() for x in c if x.startswith('couple ')]
    assert [x[:5] for x in data]==[['couple',str(i),str(j),str(r),'0'] for i in range(3) for j in range(i,3) for r in (1,2,3,4,6,8)]
    assert [x[1:4] for x in data if int(x[5])+int(x[6])>0]==[['0','0','8']]
    cuts=[x for x in c if x.startswith('separate ')]
    assert len(cuts)==sum(int(x[5]) for x in data)
    G=list(bricks())[1][2]
    join=nx.compose(G,nx.relabel_nodes(G,{x:x+12 for x in G}))
    join.add_edges_from((x,x+12) for x in range(8))
    for row in cuts:
        left,score=row.split(' score ')
        w,f=map(ast.literal_eval,left.split(' W ')[1].split(' F '))
        assert len(nodes(w))==22 and len(w)==11 and len(nodes(f))==24 and len(f)==12
        assert all(join.has_edge(*e) for e in w+f) and len(set(w)&set(f))==int(score)>2
        assert sum(maximum_score(G,{(x-a,y-a) for x,y in w if a<=x<y<a+12}) for a in (0,12))<=2
    assert ast.literal_eval(c[-2])=={'no':36}
    strengthened=read('cone')
    assert len(strengthened)==14
    for i,n in enumerate((9,11,13,15,25,27)):
        for j,engine in enumerate(('Cadical195','Glucose4')):
            tag,size,status,model=strengthened[1+2*i+j].split(' ',3)
            assert (tag,int(size))==(engine,n)
            if n>9:assert (status,model)==('UNSAT','-')
            else:
                assert status=='SAT'
                H=nx.Graph(ast.literal_eval(model))
                assert len(H)==9 and all(len(mm(without(H,[x])))==4 for x in H)
                assert maximum_score(H,{(0,1),(2,3),(4,5)})==1
    print('structural audit OK: 8 slice/degree UNSAT, cone 25 raw LIMIT / strengthened UNSAT, 36 coupled negatives')

def heavy():
    s=read('stress')
    assert [x.split()[2] for x in s if x.startswith('legacy ')]==['ports-4-1','ports-5-1']
    assert [x for x in s if x.startswith('PM count')]==[f'PM count {n} {prod(range(1,n,2))}' for n in (20,32,42)]
    actual=[x.split() for x in s[:-2] if not x.startswith(('legacy ','PM count'))]
    cases_=list(corpus())
    assert len(cases_)==len(actual)==98
    for (l,g),(tag,N,d,y,q,r,p,cuts) in zip(cases_,actual):
        assert (l,len(g),len(g)-2*len(mm(g)))==(tag,int(N),int(d))
        assert int(y) in (0,1) and min(map(int,(q,r,p,cuts)))>=0
        if l.startswith('mix-') and l.endswith(('-0','-1')):
            assert int(d)>0 and int(p)>0 and int(y)==1
            if len(g)>23:assert int(cuts)>0
    assert sum(int(x[3]) for x in actual)==17
    assert payload(s,'summary ')=={'chain':9,'enumerator':95,'graphs':98,'legacy':2,'yes':17}
    big=read('large')
    assert len(big)==9
    for row,(r,j) in zip(big[:8],[(r,j) for r in (10,15,21,25) for j in (0,1)]):
        prefix,u,v=row.rsplit(' ',2)
        assert prefix==f'ladder {r} {j} {2*r+10*j} {fib(r+1)*(945 if j else 1)}'
        assert int(u)>0 and int(v)>0
    print('stress OK: 98 compositions and controls, 8 large ladder cases')

def screen():
    assert len(read('screen',False))==54 and all('getaddrinfo failed' in s for s in read('screen',False))
    assert '429' in read('openalex',False)[0]
    assert len(read('metadata/screen',False))==54
    def table(file):
        with open(file,encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
    assert not table('records.csv')
    rows=table('metadata/records.csv')
    assert Counter(r['database'] for r in rows)=={'zbMATH':13,'arXiv':14}
    assert len({r['title'] for r in rows})==25
    q=table('metadata/queries.csv')
    assert len(q)==54
    for r in q:
        if r['database']=='OpenAlex':assert '429' in r['status']
        else:
            assert r['status']=='ok'
            assert int(r['returned'])==sum((v['database'],v['number'])==(r['database'],r['number']) for v in rows)
    print('search record OK: expected DNS failures and 429 acknowledged, 27 saved metadata rows')

if __name__=='__main__':
    assert __debug__
    for test in [baseline,compare,investigations,heavy,screen]:test()
    print('PASS')
