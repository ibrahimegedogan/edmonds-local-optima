"""Two pooled citation searches. Include references to link hits to seeds."""
from search import get,save,read,time
works=read('seeds_records.csv')
groups=[['W2170962268','W2104061284','W4240607823','W7167092877','W2760286125','W2899544952','W1904355337'],
        ['W2179374792','W2189218832','W2038387047','W2067839918','W2103599375']]
data=[['group','cites','id','title','year','url','pdf','terms']]
log=[['group','ids','total','returned','status']]
for i,b in enumerate(groups,1):
    try:
        r=get('https://api.openalex.org/works',{'filter':'cites:'+'|'.join(b),'per_page':100,'select':'id,title,doi,publication_year,referenced_works,best_oa_location,abstract_inverted_index'})
        for t in r['results']:
            hits=sorted({id.split('/')[-1] for id in t['referenced_works']}&set(b))
            text=t['abstract_inverted_index'] or {}
            keywords=[s for s in text if any(k in s.lower() for k in ('b-color','b-colour','b-chrom','co-bipar','augmenting','matching','b-perfect'))]
            loc=t.get('best_oa_location') or {}
            data.append([i,' '.join(hits),t['id'].split('/')[-1],t['title'],t.get('publication_year'),t.get('doi') or loc.get('landing_page_url'),loc.get('pdf_url'),' '.join(keywords)])
        log.append([i,' '.join(b),r['meta']['count'],len(r['results']),'ok' if len(r['results'])==r['meta']['count'] else 'partial'])
    except Exception as ex:log.append([i,' '.join(b),'','',str(ex)])
    print(log[-1],flush=True)
    save('citing.csv',data)
    save('citing_queries.csv',log)
    if '429' in log[-1][-1]:break
    time.sleep(2)
