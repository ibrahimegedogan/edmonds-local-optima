"""Secondary literature indexes. Preserve identifiers and query status, not full text."""
from literature import get,csvfile,time
from urllib.error import HTTPError
import re
Z=['"k-maximal matching"', '"k-maximal matchings"', '"3-maximal matching"', '"2-maximal matching"', '"k-maximal independent"', '"2-maximal independent"', '"k-maximal independence"','"k-maximality" & "matching"', '"strongly maximal matching"', '"minimum maximal matching" & "augmenting paths"', '"equimatchable" & "augmenting path"', '"short augmenting paths" & "NP-complete"', '"shortest augmenting path" & "nonmaximum"', '"shortest augmenting path" & "non-maximum"', '"non-maximum matching" & "augmenting path"', '"minimal maximal matching" & "augmenting"', '"bounded length augmenting paths"', '"maximal independence" & "Manlove"', '"minimum maximal matching" & "subdivision"', '"maximal matchings" & "Manlove"','"minimum maximal matching" & "packing"','"maximal matching" & "shortest augmenting"']
if __name__=='__main__':
    log=[['query','result','returned']]
    found=[['query','zbMATH','year','title','author codes','doi']]
    for z in Z:
        try:
            d=get('https://api.zbmath.org/v1/document/_search',dict(search_string=z,results_per_page=50))
            log.append([z,d['status']['nr_total_results'],len(d['result'])])
            for item in d['result']:
                t=item.get('title') or {}
                if isinstance(t,dict):t=t.get('title',str(t))
                a=' '.join(s for b in (item.get('contributors',{}).get('authors') or []) for s in (b.get('codes') or []))
                doi=' '.join(str(b.get('identifier')) for b in item.get('links',[]) if b.get('type')=='doi')
                found.append([z,item.get('id'),item.get('year'),t,a,doi])
        except HTTPError as e:
            log.append([z,str(e.code)+' '+e.read(150).decode('utf8','replace'),''])
        except Exception as e:
            log.append([z,str(e),''])
        print(z,str(log[-1][1])[:36],flush=True)
        csvfile('zb_queries.csv',log)
        csvfile('zb_records.csv',found)
        time.sleep(.65)
