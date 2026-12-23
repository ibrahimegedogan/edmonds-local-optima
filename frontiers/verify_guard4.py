"""Reproduce both the one-sided k=4 reduction and unsuccessful variants."""
from itertools import product
from common import Model, check_matching
from audit_sparse import concrete, facts
from guard4 import build,split
from routers import guard


def reject_signs(m,n,pattern,bits):
    for t,h in enumerate(product((0,1),repeat=n)):
        choices=[]
        for i,C in enumerate(pattern):
            z=m.var(('bad',t,i))
            choices.append(z)
            for j,v in enumerate(C):
                m.cnf.append([-z,(-1 if h[abs(v)-1] else 1)*bits[i,j]])
        m.cnf.append(choices)


def symbolic(n,pattern):
    for mode in ('NO','any','other','upper'):
        m=Model()
        bits={(i,j):m.var(('sign',i,j)) for i,c in enumerate(pattern) for j in range(len(c))}
        L,R,E,_,_=build(n,pattern,signs=bits)
        if mode=='NO':
            reject_signs(m,n,pattern,bits)
        m.witness(L,R,E,4+(mode=='upper'))
        if mode=='other':
            m.cnf.append([-m.X['tip'],-m.Y['y']])
        m.solve('sign pattern '+str(pattern)+' '+mode,mode=='any')


def lift(n,C,data,h):
    L,R,E,W,Z=data
    nbrs={}
    for u,v in E:
        if u.startswith('r') and v in Z:
            nbrs[u]=v
    path={(u,nbrs['r'+v[1:]]):v[1:] for u,v in E if u in W and v.startswith('c')}
    M=[('x','qtip'),('G','q'),('B','z'),('p','H')]
    for i,t in enumerate(h):
        M.extend([('s%d'%i,'z%d'%i),('t%d.%d'%(i,t),'a%d'%i)])
    sat=True
    for i,row in enumerate(C):
        opts=[j for j,v in enumerate(row) if h[abs(v)-1]==int(v>0)]
        sat &= bool(opts)
        M.append(('b%d'%i,'l%d.%d'%(i,(opts or [0])[0])))
    rows=sorted(set(W)-{i for i,j in M})
    cols=sorted(set(Z)-{j for i,j in M})
    assert len(rows)==len(cols)
    used=set()
    for u,v in zip(rows,cols):
        z=path[u,v]
        used.add(z)
        M.extend([(u,'c'+z),('r'+z,v)])
    M.extend((u,'c'+u[1:]) for u in nbrs if u[1:] not in used)
    assert check_matching(L,R,E,M)==('tip','y',4+sat)
    return int(sat)


def old(n,C,mask):
    g=guard(n,C)
    L,R,E,W,Z=g
    if mask&1:
        E['B','H']=True
    if mask&2:
        E['G','A']=True
    if mask&4:
        for i,j in list(E):
            if i.startswith('r') and j=='H':
                del E[i,j]
    if mask&8:
        for u in W:
            for t in range(2):
                a,r='cH'+u+str(t),'rH'+u+str(t)
                L.append(r)
                R.append(a)
                E[u,a]=E['G',a]=E[r,a]=E[r,'H']=True
    if mask&16:
        for j in range(len(C)):
            for u in W:
                E[u,'h%d'%j]=True
    return g


def main():
    print('facts: n m maximum_degree girth degeneracy arboricity contains_K33 PM planar connected')
    patterns=[(1,[[1],[1]]),(2,[[1,2],[1],[2]]),(2,[[1,2]]*4)]
    for n,C in patterns:
        symbolic(n,C)
    pos=neg=0
    for n,C,goal in [(1,[[1],[-1]],False),(1,[[1],[1]],True),(2,[[1,2],[-1],[-2]],False),
                     (3,[[1,2,3],[-1,2,-3]],True),(3,[[1,2,3],[-1],[-2],[-3]],False),
                     (2,[[1,2],[1,-2],[-1,2],[-1,-2]],False)]:
        print('formula',C)
        for h,K in [(n,C),split(n,C)]:
            data=build(h,K)
            info=facts(*data[:3])
            assert info[3]==4 and info[7] and info[-1]
            if (h,K)==split(n,C):
                assert info[4:7]==(2,2,False)
            concrete('one-sided',data,4,goal)
            for bits in product((0,1),repeat=h):
                if lift(h,K,data,bits):
                    pos+=1
                else:
                    neg+=1
    print('direct lifts',pos,neg)
    bad=[[1],[-1]]
    concrete('one-sided no tail',build(1,bad,0),3,True,True)
    broken=build(1,bad)
    for u,v in list(broken[2]):
        if u=='G' and v.startswith('c'):
            del broken[2][u,v]
    concrete('deleted G routes',broken,4,True,True)
    for mask in [0,1,2,3,4,5,6,7,13,29]:
        concrete('early mask '+str(mask),old(1,bad,mask),4,None,True)
    for n,C in [(1,bad),(2,[[1,2],[-1],[-2]])]:
        for k in [3,4]:
            concrete('two-sided base',guard(n,C,d=0),k,None,True)
    for mask in (0,3,13,29):
        concrete('two variables mask '+str(mask),old(2,[[1,2],[-1],[-2]],mask),4,None,True)
    print('PASS')


if __name__=='__main__':
    main()
