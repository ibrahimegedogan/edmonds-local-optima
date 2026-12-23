"""Recompute the dated search and test counts offline. Python 3.10+."""
import csv
import re
from collections import Counter
from pathlib import Path

def rows(stem):
    with Path(__file__).with_name(stem+'.csv').open(encoding='utf-8',newline='') as f:
        return list(csv.DictReader(f))

def ids(source, key='id'):
    return {x[key] for x in source}

def verify():
    assert __debug__
    queries=rows('web_queries')
    assert Counter(x['channel'] for x in queries)=={'web':69,'arXiv full text':10}
    title=rows('seeds_queries')
    assert len(title)==11 and sum(x['status']=='ok' for x in title)==7
    assert sum('429' in x['status'] for x in title)==4
    cited=rows('citing')+rows('thesis_citing')
    cq=rows('citing_queries')+rows('thesis_citing_queries')
    assert len(cq)==3 and all(x['status']=='ok' for x in cq)
    assert sum(int(x['returned']) for x in cq)==len(cited)
    a,b=ids(rows('seeds_records')),ids(cited)
    assert (len(a),len(b),len(a|b))==(107,122,203)
    for wid,n in [('W413067559',14),('W2170962268',12),('W7167092877',3)]:
        assert len(ids(x for x in cited if wid in x['cites'].split()))==n
    print('OpenAlex:',len(a),'title,',len(b),'citing,',len(a|b),'distinct IDs.')
    zb=ids(rows('zb_hits'),'zb')
    zq=rows('zb_search')
    zr=rows('zb_retries')
    assert len(zq)==28 and ids(x for x in zq if x['status']!='ok')==ids(zr)=={'21','25'}
    for x in zr:
        assert x['status']=='ok'
        zb |= ids(rows('zb_supplement_'+x['id']))
    assert len(zb)==87
    print('zbMATH:',len(zb),'distinct IDs.')
    links=rows('oc_list')
    log=rows('oc_log')
    assert len(log)==12 and all(x['status']=='ok' for x in log)
    assert len(links)==sum(int(x['citing']) for x in log)==275
    def tags(t,k):
        return {s.lower() for s in re.findall(k+r':(\S+)',t)}
    targets={}
    for x in links:
        t=x['citing_entry']
        omid,=tags(t,'omid')
        targets.setdefault(omid,set()).update(tags(t,'doi'))
        assert tags(t,'arxiv') or tags(t,'doi')
    assert Counter(map(len,targets.values()))=={0:10,1:195,2:1}
    dt=rows('doi_titles')
    assert set.union(*targets.values())==ids(dt,'doi')
    assert len(dt)==197 and all(x['title'] for x in dt)
    assert sum(x['status']=='Crossref' for x in dt)==95
    print('OpenCitations:',len(links),'links,',len(targets),'distinct OMIDs,',len(dt),'DOIs.')
    tests=rows('partitions')
    assert {(int(x['h']),int(x['p'])) for x in tests}=={(h,p) for h in range(1,5) for p in range(1,h+1)}
    for x in tests:
        assert int(x['boards'])==1<<(int(x['h'])**2)
        assert int(x['gap_zero'])+int(x['gap_one'])==int(x['boards'])
    total=[sum(int(x[k]) for x in tests) for k in ('boards','gap_zero','gap_one','gap_above_one')]
    assert total==[263714,148855,114859,0]
    assert sum(int(x['boards']) for x in tests if int(x['p'])>=2)==197648
    print('Coloring checks (total, zero, one, larger):',total)

if __name__=='__main__':
    verify()
