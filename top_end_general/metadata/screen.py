"""Read-only metadata search. Results go to files next to this script."""
import csv
from pathlib import Path
from urllib.request import Request, urlopen
from urllib.parse import urlencode
from urllib.error import HTTPError
from xml.etree import ElementTree as ET
import json, time

queries = [
    '"co-extensible" AND "matching"',
    '"matching covered" AND "2-extendable"',
    '"matching covered" AND "mutually exclusive"',
    '"matching with conflict pairs"',
    '"perfect matching" AND "conflict graph"',
    '"perfect matching" AND "maximum overlap"',
    '"perfect matchings" AND "at most one edge" AND "matching covered"',
    '"tight cuts" AND "bricks" AND "barriers"',
    '"Kotzig" AND "canonical partition" AND "matching"',
    '"local search" AND "shortest augmenting path"',
    '"k-maximal matchings"',
    '"Manlove" AND "maximal matchings" AND "hierarchy"',
    '"Manlove" AND "beta" AND "maximal matchings"',
    '"matching covered" AND "non-extendable matching"',
    '"perfect matching" AND "exclusive edges"',
    '"perfect matchings" AND "forcing number" AND "extendability"',
    '"robust matching" AND "overlap"',
    '"anti-Kekulé" AND "extendable"'
]
def get(url, **params):
    req=Request(url+"?"+urlencode(params),headers={"User-Agent":"MatchingThresholdBibliography/1.0"})
    with urlopen(req,timeout=15) as f:
        return f.read()
def query(db,q):
    if db=="OpenAlex":
        data=json.loads(get("https://api.openalex.org/works",search=q,per_page=25,select="id,title,publication_year,doi"))
        return data["meta"]["count"],[(r["id"],r["publication_year"],r["title"],r["doi"]) for r in data["results"]]
    if db=="zbMATH":
        try:
            data=json.loads(get("https://api.zbmath.org/v1/document/_search",search_string=q,results_per_page=25))
        except HTTPError as e:
            if e.code==404 and b'No results found' in e.read():
                return 0,[]
            raise
        return data["status"]["nr_total_results"],[(r.get("id"),r.get("year"),(r.get("title") or {}).get("title"),
            " ".join(d.get("identifier","") for d in r.get("links",[]) if d.get("type")=="doi")) for r in data["result"]]
    data=ET.fromstring(get("https://export.arxiv.org/api/query",search_query=q,max_results=25))
    return data.findtext("{*}totalResults"),[(r.findtext("{*}id"),r.findtext("{*}published","")[:4],
            " ".join(r.findtext("{*}title","").split()),r.findtext("{*}doi")) for r in data.findall("{*}entry")]
def save(name,rows):
    with Path(__file__).with_name(name).open("w",encoding="utf-8",newline="") as f:
        csv.writer(f).writerows(rows)
if __name__=="__main__":
    log=[("database","number","query","total","returned","status")]
    records=[("database","number","id","year","title","doi")]
    for db in ("OpenAlex","zbMATH","arXiv"):
        for i,q in enumerate(queries,1):
            if db=="arXiv":
                q=" AND ".join("all:"+token for token in q.split(" AND "))
            elif db=="zbMATH":
                q=q.replace(" AND "," & ")
            try:
                total,items=query(db,q)
                log.append((db,i,q,total,len(items),"ok"))
                records.extend((db,i,*row) for row in items)
            except Exception as exc:
                log.append((db,i,q,"","",str(exc)[:160]))
            print(db,i,*log[-1][3:],flush=True)
            save("queries.csv",log)
            save("records.csv",records)
            time.sleep(3.3 if db=="arXiv" else .8)
