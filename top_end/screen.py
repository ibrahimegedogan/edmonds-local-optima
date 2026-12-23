"""Public metadata only. Run inside top_end. Saves status even for failed endpoints."""
from pathlib import Path
import csv, json, time
from urllib.error import HTTPError
from urllib.request import urlopen, Request
from urllib.parse import urlencode
from xml.etree import ElementTree as ET

queries = [
    '"k-maximal matching"', '"k-maximal independent set" AND "Manlove"',
    '"2-maximal independence number"', '"minimaximal and maximinimal optimisation problems"',
    '"longest shortest augmenting path"', '"maximum shortest augmenting path"',
    '"length of a shortest augmenting path" AND "non-maximum matching"',
    '"unique perfect matching" AND "triangular" AND "bipartite"',
    '"unique perfect matching" AND "Kotzig"', '"matching covered" AND "removable" AND "matching"',
    '"minimum maximal independent set" AND "bipartite" AND "NP-complete"',
    '"maximum matchings" AND "forbidden edges"', '"k-maximal" AND "augmenting path"',
    '"minimum k-maximal" AND "independent"', '"matching theory" AND "Plummer" AND "Lovasz"',
    '"(nu-c)-maximal matching"', '"(alpha-c)-maximal independent set"',
    '"shortest augmenting path" AND "near-perfect matching" AND "NP-hard"',
    '"perfect matching" AND "anti-forcing" AND "bipartite"',
    '"k-maximal matchings"', '"2-maximal matching"', '"k-maximal independent"',
    '"transversal matroid" AND "girth"', '"all allowed edges" AND "bipartite"',
    '"Hall set" AND "parameterized complexity"', '"independent domination" AND "bipartite"',
]
arxiv = ['all:"k-maximal matching"', 'all:"k-maximal independent set"',
         'all:"longest shortest augmenting path"', 'all:"maximum shortest augmenting path"',
         'all:"unique perfect matching" AND all:"Kotzig"', 'all:"triangular" AND all:"unique perfect matching"']
def get(url, **params):
    with urlopen(Request(url+'?'+urlencode(params),headers={'User-Agent':'MatchingBibliography/1.0'}),timeout=17) as f:
        return f.read()

def search(db, q):
    if db=='OpenAlex':
        r=json.loads(get('https://api.openalex.org/works',search=q,per_page=30,select='id,title,publication_year,doi'))
        return r['meta']['count'], [(p['id'],p['publication_year'],p['title'],p['doi']) for p in r['results']]
    if db=='zbMATH':
        try:
            r=json.loads(get('https://api.zbmath.org/v1/document/_search',search_string=q.replace(' AND ',' & '),results_per_page=30))
        except HTTPError as exc:
            body=exc.read()
            if exc.code==404 and b'No results found' in body:
                return 0,[]
            raise
        return r['status']['nr_total_results'], [(p.get('id'),p.get('year'),(p.get('title') or {}).get('title'),
            ' '.join(a.get('identifier','') for a in p.get('links',[]) if a.get('type')=='doi')) for p in r['result']]
    r=ET.fromstring(get('https://export.arxiv.org/api/query',search_query=q,max_results=30))
    return r.findtext('{*}totalResults'), [(p.findtext('{*}id'),p.findtext('{*}published','')[:4],
        ' '.join(p.findtext('{*}title','').split()),p.findtext('{*}doi')) for p in r.findall('{*}entry')]

def write(name,data):
    with Path(name).open('w',encoding='utf8',newline='') as f:
        csv.writer(f).writerows(data)

if __name__=='__main__':
    logs=[('database','i','search','reported','returned','status')]
    hits=[('database','i','id','year','title','doi')]
    for db in ('OpenAlex','zbMATH','arXiv'):
        for i,q in enumerate(arxiv if db=='arXiv' else queries,1):
            try:
                total,items=search(db,q)
                logs.append((db,i,q,total,len(items),'ok' if str(total)==str(len(items)) else 'check cap'))
                hits.extend((db,i,*row) for row in items)
            except Exception as e:
                logs.append((db,i,q,'','',str(e)[:150]))
            print(db,i,*logs[-1][3:],flush=True)
            write('queries.csv',logs)
            write('records.csv',hits)
            time.sleep(3.3 if db=='arXiv' else .8)
