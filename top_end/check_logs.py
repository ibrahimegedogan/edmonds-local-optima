"""Check the saved runs and local documentation links. Does not start any solvers."""
import ast
import csv
import re
import sys
from pathlib import Path
from collections import Counter

def read(file):
    return Path(file).read_text(encoding='utf-8-sig')

def rows(name):
    data=read(name+'.log').splitlines()
    assert data[-1]=='PASS',name
    return [ast.literal_eval(s[s.index('{'):]) for s in data if '{' in s]

def main():
    assert __debug__
    total=Counter()
    for name in ['verify','general','bip']:
        for row in rows(name):
            row.pop('delta_max_seen',None)
            total.update(row)
    print('Enumeration totals',dict(total))
    assert [total[k] for k in ('graphs','matchings','peel_reconstructions','independent_tests')]==[139387,4723629,1562796,396008]
    sat=rows('sat')
    assert len(sat)==4 and sat[:2]==sat[2:]
    tx=rows('transfers')
    assert len(tx)==2 and tx[0]==tx[1]
    assert tx[0]['triangle_free']+tx[0]['triangle']==1024
    assert sat[1]['no_clique_yes']+sat[1]['clique_no']==115
    print('Saved CaDiCaL and Glucose summaries agree')
    a,=rows('separators')
    assert a['fails']+a['holds']==22584
    rows('examples')
    rows('audit_extra')
    for name in ['probe','probe_more']:
        assert all(' SAT ' in line for line in read(name+'.log').splitlines())
    queries=list(csv.DictReader(read('queries.csv').splitlines()))
    records=list(csv.DictReader(read('records.csv').splitlines()))
    assert len(queries)==58
    for q in queries:
        assert q['status'] in {'ok','check cap'}
        count=sum((p['database'],p['i'])==(q['database'],q['i']) for p in records)
        assert count==int(q['returned'])
    print('Public index queries',len(queries),'records',len(records))
    for file in ['report.md','literature.md']:
        doc=read(file)
        assert doc.count('$$')%2==0
        assert all(x.count('$')%2==0 for x in doc.splitlines())
        links=re.findall(r'\]\(([^)]+)\)',doc)
        for link in links:
            if link.startswith(('https://','#')):
                continue
            assert Path(link.partition('#')[0]).is_file(),link
        print(file,'local links resolved, total links',len(links))
    print('PASS')

if __name__=='__main__':
    main()
