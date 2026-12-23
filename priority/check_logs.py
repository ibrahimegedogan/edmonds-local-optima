"""Verify solver logs and index counts from disk without consulting an index."""
from collections import Counter
from pathlib import Path
import csv
here = Path(__file__).resolve().parent
def rows(stem):
    with (here/(stem+'.csv')).open(encoding='utf-8',newline='') as f:
        return list(csv.DictReader(f))

assert __debug__
grid={(h,p,k,s) for h in range(1,5) for p in range(1,h+1)
      for k in [3,4,5,6] for s in [2,3]}
grid.update([(5,3,4,2),(5,4,5,2),(3,2,8,2),(2,2,5,5),(6,2,3,2)])
expected={'unrestricted':'SAT','weak_limit':'SAT','false_positive':'UNSAT',
          'upper':'UNSAT','multiple':'UNSAT','wrong_hole':'UNSAT','free_internal':'UNSAT'}
def verify(stem, tests):
    entries=rows(stem)
    wanted={(param, key):result for param in grid for key,result in tests.items()
            if not (key=='free_internal' and param[2]==3)}
    seen={(tuple(int(w[t]) for t in ['h','p','k','s']),w['test']):w['both_solvers']
          for w in entries}
    assert len(seen)==len(entries) and wanted==seen
    print(stem,len(grid),'tuples',len(entries),'rows',dict(Counter(seen.values())))
    return seen
assert verify('symbolic_runs',expected)==verify('sat_runs',expected)
verify('layers',{'cross_layer':'UNSAT'})
idx={}
total=0
for prefix in ['','second_','adjacent_']:
    a=rows(prefix+'queries')
    total+=len(a)
    for q in a:
        assert q['status']=='ok' or (prefix,q['id'],q['reported'],q['received']) in [
          ('','10','123','100'),('second_','1','123','23')]
    for w in rows(prefix+'works'):
        idx[w['id']]=w
page1={w['id'] for w in rows('works') if '10' in w['queries'].split()}
page2={w['id'] for w in rows('second_works') if '1' in w['queries'].split()}
print('Two pages of query 10, unique IDs',len(page1|page2))
print('OpenAlex requests',total,'unique IDs',len(idx),'with indexed abstract',
      sum(w['indexed_abstract']=='True' for w in idx.values()))
print('zbMATH requests',len(rows('zb_queries')),'unique IDs',
      len({w['zbMATH'] for w in rows('zb_records')}))
