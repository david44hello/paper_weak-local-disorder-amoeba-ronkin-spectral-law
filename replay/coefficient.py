#!/usr/bin/env python3
"""20261213__14::19 ET | Exact directed coefficient and bad routing controls."""
# version 0.10 — Integer minors, local matchings, polynomial extraction modulo a prime and exact corner tests.
import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from math import comb, factorial, prod
from itertools import product
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from flint import fmpz_mat, nmod_mat
from sweep import terms

PRIME = 1000000007

def inside(point,shape,radius):
    if shape=='square':
        return max(map(abs,point))<=radius
    if shape in ('diamond','octa'):
        return sum(map(abs,point))<=radius
    if shape=='tilt':
        # |x+sqrt(2)y| and |y-sqrt(2)x| <= sqrt(3)*r by integer arithmetic.
        def test(xx,yy):
            lhs=xx*xx+2*yy*yy-3*radius**2
            rhs=-2*xx*yy
            if lhs<=0 and rhs>=0:
                return True
            if lhs>0 and rhs<0:
                return False
            if lhs>0:
                return lhs**2<=2*rhs**2
            return lhs**2>=2*rhs**2
        xx,yy=point
        return test(xx,yy) and test(yy,-xx)
    raise ValueError(shape)

def section(model,shape,radius,energy):
    bands={'D':2,'F':1,'H2':2,'H3':3}[model]
    scale=5 if model in ('H2','H3') else 1
    spatial=3 if model=='H3' else 2
    sites=[pt for pt in product(range(-2*radius-2,2*radius+3),repeat=spatial)
           if inside(pt,shape,radius+1)]
    labels=[(pt,orb) for pt in sites for orb in range(bands)]
    index={key:idx for idx,key in enumerate(labels)}
    matrix=(-energy*scale)*np.eye(len(labels),dtype=np.int64)
    for dest in sites:
        for row,col,hop,weight in terms(model):
            key=(tuple(xx-dd for xx,dd in zip(dest,hop)),col)
            if key in index:
                matrix[index[dest,row],index[key]]+=round(scale*weight)
    core=[idx for idx,(pt,_) in enumerate(labels) if inside(pt,shape,radius)]
    shell=sorted(set(range(len(labels)))-set(core))
    return matrix,labels,core,shell

def distance(left,right):
    return max(abs(aa-bb) for aa,bb in zip(left[0],right[0]))

def exact_minor(base,core,rows,cols):
    lhs=[idx for idx in core if idx not in rows]
    rhs=[idx for idx in core if idx not in cols]
    return int(fmpz_mat(base[np.ix_(lhs,rhs)].tolist()).det())

def holes(model,base,labels,core,shell):
    if model=='D':
        rows=[idx for idx in core if not base[idx,core].any()]
        cols=[idx for idx in core if not base[core,idx].any()]
        return rows,cols,exact_minor(base,core,rows,cols)
    ports=[idx for idx in core if min(distance(labels[idx],labels[jj]) for jj in shell)<=1]
    pairs=sorted(product(ports,ports),key=lambda pair:-distance(labels[pair[0]],labels[pair[1]]))
    for row,col in pairs:
        if row!=col:
            value=exact_minor(base,core,[row],[col])
            if value:
                return [row],[col],value
    raise ArithmeticError('no nonzero marked minor')

def route(labels,shell,rows,cols):
    sources=sorted(shell+rows)
    targets=sorted(shell+cols)
    for radius in [1,2,3]:
        graph=csr_matrix([[distance(labels[aa],labels[bb])<=radius and
                           not(aa in rows and bb in cols) for bb in targets] for aa in sources])
        perm=maximum_bipartite_matching(graph,perm_type='column')
        if min(perm)<0:
            continue
        matching=[(left,targets[pos]) for left,pos in zip(sources,perm.tolist())]
        assert sorted(right for _,right in matching)==targets
        assert all(distance(labels[left],labels[right])<=radius for left,right in matching)
        inversions=sum(aa>bb for ii,aa in enumerate(perm.tolist()) for bb in perm.tolist()[ii+1:])
        return radius,matching,(-1)**(sum(sources)+sum(targets)+inversions)
    raise ArithmeticError('no geometric matching')

def determinant_at(base,edges,point,modular):
    changed=base.copy()
    for row,col in edges:
        changed[row,col]+=point
    if modular:
        return int(nmod_mat((changed%PRIME).tolist(),PRIME).det())
    return int(fmpz_mat(changed.tolist()).det())

def leading(base,edges,modular):
    degree=len(edges)
    numer=sum((-1)**(degree-jj)*comb(degree,jj)*determinant_at(base,edges,jj,modular)
              for jj in range(degree+1))
    if modular:
        return numer*pow(factorial(degree),-1,PRIME)%PRIME
    value,rest=divmod(numer,factorial(degree))
    assert rest==0
    return value

def verify(config):
    model,shape,radius,energy=config
    base,labels,core,shell=section(*config)
    rows,cols,minor=holes(model,base,labels,core,shell)
    assert minor and minor%PRIME
    reach,edges,sign=route(labels,shell,rows,cols)
    expected=minor*sign
    mod=leading(base,edges,True)
    assert mod==expected%PRIME
    direct=None
    if len(labels)<=58:
        direct=leading(base,edges,False)
        assert direct==expected
    broken=[(edges[0][0],edges[1][1])]+edges[1:]
    assert len(set(cc for _,cc in broken))<len(broken)
    bad=leading(base,broken,True)
    assert bad==0 and mod!=bad
    return dict(model=model,shape=shape,core_radius=radius,energy=energy,labels=labels,
                rows=rows,cols=cols,n=len(labels),degree=len(edges),range=reach,matching=edges,
                sign=sign,integer_minor=str(minor),expected=str(expected),
                direct=None if direct is None else str(direct),modular=mod,broken=bad)

def main():
    assert leading(np.eye(2,dtype=int),[(0,1),(1,0)],True)==PRIME-1
    assert leading(np.eye(2,dtype=int),[(0,1),(1,0)],False)==-1
    if '--test' in sys.argv:
        return
    cases=[(model,shape,radius,0 if model=='D' else 2)
           for model in ['F','D','H2'] for shape in ['diamond','tilt','square']
           for radius in [1,2]]
    cases.extend([('H3','octa',1,2),('F','diamond',3,2)])
    folder=Path('integer')
    folder.mkdir(exist_ok=True)
    targets=[folder/(f'{model}_{shape}_{radius}.json') for model,shape,radius,_ in cases]
    pending=[(path,case) for path,case in zip(targets,cases) if not path.exists()]
    with ProcessPoolExecutor(max_workers=int(os.environ['REPLAY_THREADS'])) as pool:
        for (path,case),result in zip(pending,pool.map(verify,[case for _,case in pending])):
            tmp=path.with_suffix('.tmp')
            tmp.write_text(json.dumps(result,allow_nan=False))
            tmp.replace(path)
            print(case,result['n'],result['degree'],result['range'],result['modular'],flush=True)
    assert all(path.exists() for path in targets)

if __name__=='__main__':
    main()
