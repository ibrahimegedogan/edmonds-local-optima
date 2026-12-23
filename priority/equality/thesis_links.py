"""Two pooled citation searches. Include references to link hits to seeds."""
from search import get,save,read,time
works=read('seeds_records.csv')
groups=[['W413067559','W7120431804','W7252725517','W2274798219','W7163869906','W2257542862','W2531852766','W4412227027']]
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
    save('thesis_citing.csv',data)
    save('thesis_citing_queries.csv',log)
    if '429' in log[-1][-1]:break
    time.sleep(2)
