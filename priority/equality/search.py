"""Public bibliographic search snapshot for the equality problem.
Run in a copy to preserve the date of the CSV files. No credentials required.
"""
from pathlib import Path
import csv, json, time, sys, re
from urllib.parse import urlencode
from urllib.request import urlopen, Request
from urllib.error import HTTPError
P=Path(__file__).resolve().parent
def get(url,params):
    for i in range(3):
        try:
            req=Request(url+'?'+urlencode(params),headers={'User-Agent':'EqualityLiteratureCheck/1.0'})
            with urlopen(req,timeout=19) as f: return json.load(f)
        except HTTPError as ex:
            if ex.code==404:
                data=ex.read(350).decode('utf-8','replace')
                if 'No results found' in data: return None
            if i==2 or ex.code not in (429,500,502,503,504): raise
        except OSError:
            if i==2: raise
        time.sleep(2**(i+1))
def save(name,rows):
    with (P/name).open('w',newline='',encoding='utf-8') as f: csv.writer(f).writerows(rows)
def read(name):
    with (P/name).open(encoding='utf-8',newline='') as f:return list(csv.DictReader(f))
def screen(prefix,qs):
    ds={}
    logs=[['id','query','reported','received','status']]
    for q,query in enumerate(qs,1):
        received=0
        n=None
        try:
            for page in range(1,6):
                x=get('https://api.openalex.org/works',{**query,'page':page,'per_page':100,'select':'id,title,doi,publication_year,cited_by_count,abstract_inverted_index,primary_location,best_oa_location'})
                n=x['meta']['count']
                for paper in x['results']:
                    received+=1
                    id=paper['id'].rsplit('/',1)[-1]
                    loc=paper.get('primary_location') or {}
                    oa=paper.get('best_oa_location') or {}
                    if id not in ds:
                        words=paper.get('abstract_inverted_index') or {}
                        terms=sorted(set(w.lower().strip(' ,.;:()') for w in words if re.search('b.color|b.colour|b.chrom|bipart|b.perfect|b.chromo|equal|equality|matchin|equimatch|above|b.dom|dominant|co.np|conp|biclique|augment|independen|stability|b.estav|b.colora',w,re.I)))
                        ds[id]=[[],id,paper['publication_year'],paper['title'],paper.get('doi') or loc.get('landing_page_url'),oa.get('pdf_url') or loc.get('pdf_url'),paper['cited_by_count'],bool(words),' '.join(terms)]
                    ds[id][0].append(str(q))
                if received>=n or not x['results']:break
                time.sleep(.45)
            status='ok' if n==received else 'partial'
        except Exception as ex:status=str(ex)
        logs.append([q,str(query),n,received,status])
        print(q,n,received,status,flush=True)
        save(prefix+'_queries.csv',logs)
        save(prefix+'_records.csv',[['queries','id','year','title','link','pdf','citations','abstract','terms']]+[[' '.join(v[0])]+v[1:] for v in ds.values()])
        time.sleep(.4)
def title(t):return {'filter':'title.search:'+t}
seeds=[title(t) for t in [
'b coloring is NP hard on co bipartite graphs',
'optimal b colourings and fall colourings',
'b coloring of tight graphs',
'b chromatic number and related topics',
'a characterization of b perfect graphs',
'b chromatic number of a graph',
'complexity dichotomy for critical values of the b chromatic number',
'algorithmic aspects of graph colouring heuristics',
'two extensions of equimatchable graphs',
'strongly maximal matchings',
'matching gap graph',
]]
if __name__=='__main__':
    screen('seeds',seeds)
