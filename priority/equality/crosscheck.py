"""Recover titles of cited DOI targets, retry unresolved zbMATH searches separately."""
import re,time,csv
from search import read,get,save
def run():
    cols=['doi','title','status']
    table={}
    raw={doi.lower() for p in read('oc_list.csv') for doi in re.findall(r'doi:(\S+)',p['citing_entry'])}
    for stem,key in [('seeds_records','link'),('zb_hits','doi'),('citing','url'),('thesis_citing','url')]:
        for x in read(stem+'.csv'):
            doi=x[key].lower().replace('https://doi.org/','')
            if doi in raw and x['title']:table[doi]=[doi,x['title'],stem]
    batch=sorted(raw-set(table))
    for i in range(0,len(batch),10):
        group=batch[i:i+10]
        try:
            r=get('https://api.crossref.org/works',{'filter':','.join('doi:'+d for d in group),'rows':10,'select':'DOI,title'})
            for w in r['message']['items']:
                doi=w['DOI'].lower()
                if doi in raw and w.get('title'):table[doi]=[doi,w['title'][0],'Crossref']
            print(i,'matched',sum(d in table for d in group),flush=True)
        except Exception as e:
            print('failure',str(e),flush=True)
            if '429' in str(e) or i==0:break
        time.sleep(1.1)
    save('doi_titles.csv',[cols]+[table.get(k,[k,'','unresolved']) for k in sorted(raw)])
    print(len(table),len(raw),flush=True)
def retry():
    log=[['id','query','total','returned','status']]
    for saved in read('zb_search.csv'):
        if saved['status']=='ok':continue
        try:
            q=saved['query']
            r=get('https://api.zbmath.org/v1/document/_search',dict(search_string=q,results_per_page=50))
            hits=r['result'] if r else []
            n=r['status']['nr_total_results'] if r else 0
            if hits:save('zb_supplement_'+saved['id']+'.csv',[['id','title']]+[[x['id'],str(x.get('title'))] for x in hits])
            log.append([saved['id'],q,n,len(hits),'ok' if n==len(hits) else 'partial'])
        except Exception as e: log.append([saved['id'],saved['query'],'','',str(e)])
        print(log[-1],flush=True)
        save('zb_retries.csv',log)
        time.sleep(1)
if __name__=='__main__':
    run()
    retry()
