"""Separate searches on zbMATH Open and OpenCitations. Run in a copy to refresh."""
from search import get,save,time,sys
Z=['"b-chromatic number" & "co-bipartite"','"b-coloring" & "co-bipartite"','"b-colouring" & "co-bipartite"','"b-chromatic number" & "complement" & "bipartite"','"b-chromatic" & "strongly maximal"','"strongly maximal matching"','"strongly maximal matchings"','"b-chromatic" & "augmenting"','"b-chromatic number" & "equals" & "chromatic number"','"b-coloring" & "coNP-complete"','"b-chromatic number" & "NP-hard"','"b-chromatic number" & "NP-complete"','"b-perfect graphs"','"b-coloring" & "tight"','"b-chromatic" & "parameterized"','"b-chromatic" & "lower bound" & "chromatic number"','"b-chromatic number" & "matching"','"matching gap" & "bipartite"','"2-maximal matching"','"2-maximal matchings"','"2-maximal independent"','"maximal matching" & "biclique"','"maximal matching" & "augmenting path"','"b-coloring" & "chromatic number" & "complexity"','"b-colouring" & "chromatic number" & "complexity"','"b-chromatic" & "biclique"','"b-chromatic" & "perfect graphs"','"b-chromatic number" & "equal to the chromatic number"']
def zb():
    docs={}
    log=[['id','query','total','returned','status']]
    for i,q in enumerate(Z,1):
        try:
            r=get('https://api.zbmath.org/v1/document/_search',dict(search_string=q,results_per_page=100))
            hits=r['result'] if r else []
            n=r['status']['nr_total_results'] if r else 0
            for t in hits:
                key=t['id']
                title=t.get('title') or ''
                if isinstance(title,dict):title=title.get('title','')
                doi=' '.join(str(b.get('identifier')) for b in t.get('links',[]) if b.get('type')=='doi')
                if key not in docs:docs[key]=[[],key,t.get('year'),title,doi]
                docs[key][0].append(str(i))
            log.append([i,q,n,len(hits),'ok' if n==len(hits) else 'partial'])
        except Exception as ex:log.append([i,q,'','',str(ex)])
        print(i,log[-1][2:],flush=True)
        save('zb_search.csv',log)
        save('zb_hits.csv',[['queries','zb','year','title','doi']]+[[' '.join(r[0])]+r[1:] for r in docs.values()])
        if '429' in log[-1][-1]:break
        time.sleep(.95)
def oc():
    log=[['doi','citing','status']]
    hits=[['source','citing_entry','date']]
    for doi in ['10.1007/s00453-014-9921-5','10.1007/978-3-319-09174-7_9','10.1007/978-3-319-14115-2_9','10.4230/LIPIcs.WG.2026.2','10.1016/j.dam.2011.10.017','10.1002/jgt.20635','10.1016/j.dam.2010.09.006','10.48550/arXiv.1310.8313','10.48550/arXiv.2603.26214','10.1016/S0166-218X(98)00146-2','10.1016/j.dam.2017.08.008','10.1016/j.tcs.2020.02.007']:
        try:
            items=get('https://api.opencitations.net/index/v2/citations/doi:'+doi,{})
            for x in items:hits.append([doi,x['citing'],x['creation']])
            log.append([doi,len(items),'ok'])
        except Exception as ex:log.append([doi,'',str(ex)])
        print(log[-1],flush=True)
        save('oc_list.csv',hits)
        save('oc_log.csv',log)
        if '429' in log[-1][-1]:break
        time.sleep(1)
if __name__=='__main__':
    for v in sys.argv[1:]:{'zb':zb,'oc':oc}[v]()
