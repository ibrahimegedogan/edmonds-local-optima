"""Rate-limited fallback with smaller result pages for the same public searches."""
from metadata.screen import get,json,save,queries,time,HTTPError
if __name__=="__main__":
    result=[('query','total','id','year','title','doi')]
    for q in queries:
        try:
            d=json.loads(get('https://api.openalex.org/works',filter='title_and_abstract.search:'+q,per_page=10))
            print(q,d['meta']['count'])
            result.extend((q,d['meta']['count'],p['id'],p['publication_year'],p['title'],p['doi']) for p in d['results'])
            save('openalex.csv',result)
        except HTTPError as e:
            print(q,e.code,e.read()[:400])
            if e.code in (403,429):break
        time.sleep(2)
