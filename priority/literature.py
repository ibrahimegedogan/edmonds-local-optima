"""Index screen using only public bibliographic metadata. Re-running may change results."""
import json,csv,time,sys,re
from urllib.parse import urlencode, quote
from urllib.request import Request, urlopen
from pathlib import Path
P=Path(__file__).resolve().parent
def get(url,params):
    req=Request(url+'?'+urlencode(params),headers={'User-Agent':'ResearchBibliography/1.0'})
    with urlopen(req,timeout=18) as f: return json.load(f)
def csvfile(name,rows):
    with (P/name).open('w',newline='',encoding='utf-8') as f:csv.writer(f).writerows(rows)
def query(phrase):
    return {'search':phrase}
def cited(work):
    return {'filter':'cites:'+work}
def title(words):
    return {'filter':'title.search:'+words}
qs=[query(w) for w in [
'"k-maximal matching"', '"k-maximal matchings"', '"3-maximal matching"', '"2-maximal matching"', '"strongly maximal matching" AND "bipartite"', '"k-maximal independent set" AND "line graphs"', '"k-maximal independent sets" AND "Manlove"', '"2-maximal independence number"', '"minimum k-maximal"', '"k-maximality" AND "matching" AND "augmenting"', '"minimum maximal matching" AND "short augmenting paths"', '"minimum maximal matching" AND "augmenting paths" AND "bipartite"', '"equimatchable" AND "augmenting paths"', '"non-maximum matching" AND "short augmenting paths"', '"longest shortest augmenting path"', '"matching" AND "maximality" AND "augmenting paths of length 5"', '"generalized maximal independence parameters" AND "matching"', '"Minimaximal and maximinimal" AND "matching" AND "maximal"', '"k-maximal" AND "Manlove" AND "matching"', '"local optima" AND "equimatchable"', '"shortest augmenting path" AND "k-extendable"', '"k-maximal" AND "McRae" AND "matching"', '"minimum maximal matching" AND "no augmenting path"', '"well-covered" AND "k-maximal independent"'
]]+[title(w) for w in ['maximal independence parameters','maximal independence number of a graph','Generalizing NP completeness proofs for bipartite','Minimaximal and maximinimal optimisation','matchability and k maximal matchings','maximum matching local optimality','bipartite matching augmenting path length']]+[cited(w) for w in ['W1484841927','W2103599375','W2170962268','W1798700822','W7128696114','W7138909063','W7128737329']]
def screen(qs,prefix):
    logs=[('id','source','query','reported','received','status')]
    papers={}
    for i,query_params in enumerate(qs,1):
        try:
            reply=get('https://api.openalex.org/works',{**query_params,'per_page':100,'select':'id,title,doi,publication_year,primary_location,abstract_inverted_index'})
            n=reply['meta']['count']
            batch=reply['results']
            for p in batch:
                key=p['id'].rsplit('/',1)[-1]
                words=p.get('abstract_inverted_index') or {}
                terms=sorted({w.lower().strip('.,;()') for w in words if re.search(r'matching|augmenting|equimatch|.maximal|manlove|local.opt|biclique|line.graph|bipartite',w,re.I)})
                loc=p.get('primary_location') or {}
                if key not in papers:
                    papers[key]=[[],key,p['publication_year'],p['title'],p['doi'] or loc.get('landing_page_url'),loc.get('pdf_url'),bool(words),' '.join(terms)]
                papers[key][0].append(str(i))
            logs.append((i,'OpenAlex',str(query_params),n,len(batch),'truncated' if n>len(batch) else 'ok'))
        except Exception as ex:
            logs.append((i,'OpenAlex',str(query_params),'','',repr(ex)))
        print(i,logs[-1][3:],flush=True)
        csvfile(prefix+'queries.csv',logs)
        csvfile(prefix+'works.csv',[['queries','id','year','title','link','pdf','indexed_abstract','terms']]+[[" ".join(v[0])]+v[1:] for v in papers.values()])
        time.sleep(.35)
    print(len(papers),'unique works')
if __name__=='__main__':
    screen(qs,'')
