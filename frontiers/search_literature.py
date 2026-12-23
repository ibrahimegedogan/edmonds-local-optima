"""Metadata only. Public search queries, no tokens, no local source text."""
import json
import sys
import time
from urllib.parse import urlencode
from urllib.request import Request,urlopen
from urllib.error import HTTPError

queries=[
    ('"matching gap"','"bounded degree"','"maximal matching"'),
    ('"matching gap"','"equimatchable"','"parameterized"'),
    ('"k-maximal matchings"','"planar"'),
    ('"k-maximal matchings"','"treewidth"'),
    ('"k-maximal matching"','"perfect matching"','"bipartite"'),
    ('"shortest augmenting path"','"extendable bipartite"'),
    ('"shortest augmenting path"','"matching gap"'),
    ('"k-maximal matchings"',),
    ('"matching gap"','"equimatchable"'),
]
for index in ['OpenAlex','zbMATH']:
    for terms in queries:
        if '--retry-wall' in sys.argv and (index!='OpenAlex' or terms!=queries[5]):
            continue
        if index=='OpenAlex':
            url='https://api.openalex.org/works?'+urlencode(dict(search=' AND '.join(terms),
                     per_page=30,select='id,title,publication_year,doi'))
        else:
            url='https://api.zbmath.org/v1/document/_search?'+urlencode(dict(
                     search_string=' & '.join(terms),results_per_page=30))
        print(index,terms,flush=True)
        try:
            with urlopen(Request(url,headers={'User-Agent':'MathematicsBibliography/1.0'}),timeout=12) as f:
                data=json.load(f)
            if index=='OpenAlex':
                items=data['results']
                total=data['meta']['count']
            else:
                items=data.get('result') or []
                total=data['status'].get('nr_total_results')
            print('reported',total,'returned',len(items))
            for it in items:
                t=it.get('title')
                if isinstance(t,dict):
                    t=t.get('title')
                print(it['id'],it.get('year',it.get('publication_year')),t,it.get('doi') or '')
        except HTTPError as ex:
            print('HTTP',ex.code,ex.read(160).decode('utf8','replace'))
        time.sleep(0.65)
