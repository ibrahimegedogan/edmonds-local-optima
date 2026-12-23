"""Public title and abstract searches. No local files are sent."""
import json
from urllib.parse import urlencode
from urllib.request import urlopen, Request
import time
queries=[
    ('"k-maximal matchings"','"planar"'),
    ('"k-maximal matchings"','"Gallai-Edmonds"'),
    ('"shortest augmenting path"','"extendable graphs"'),
    ('"k-maximal matching"','"perfect matching"','"planar"'),
    ('"Gallai-Edmonds"','"shortest augmenting path"','"planar graphs"'),
    ('"matching mimicking networks"','"planar"'),
    ('"short paths"','"torso"','"planar graphs"'),
    ('"k-maximal matchings"',),
]
for db in ('OpenAlex','zbMATH'):
    for terms in queries:
        print(db,terms,flush=True)
        if db=='OpenAlex':
            url='https://api.openalex.org/works?'+urlencode(dict(search=' AND '.join(terms),
                        per_page=15,select='id,title,publication_year,doi'))
        else:
            url='https://api.zbmath.org/v1/document/_search?'+urlencode(dict(
                         search_string=' & '.join(terms),results_per_page=15))
        try:
            with urlopen(Request(url,headers={'User-Agent':'MathematicsBibliography/1.0'}),timeout=12) as f:
                data=json.load(f)
            if db=='OpenAlex':
                items,total=data['results'],data['meta']['count']
            else:
                items,total=data.get('result') or [],data['status'].get('nr_total_results')
            print("total",total,"returned",len(items))
            for it in items:
                t=it.get('title')
                print(it['id'],it.get('year',it.get('publication_year')),t.get('title') if isinstance(t,dict) else t,it.get('doi') or '')
        except Exception as e:
            print(type(e).__name__,str(e)[:240])
            if "getaddrinfo" in str(e) or "10013" in str(e):
                raise
        time.sleep(.7)

