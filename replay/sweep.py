#!/usr/bin/env python3
"""Finite nonnormal lattice sections. Public synthetic inputs only. 20261213__14::12 ET."""
# version 0.10 — Batched CUDA complex128 LU, seeded local perturbations and small Schur cross-checks.
import os
import sys
import math
import json
import itertools
import hashlib
from pathlib import Path
import numpy as np

def offsets(dim):
    unit=np.eye(dim,dtype=int)
    return [tuple(row) for row in unit]+[(-1,)*dim]

def terms(model):
    dim=3 if model=='H3' else 2
    zero=(0,)*dim
    left=(-1,)+(0,)*(dim-1)
    right=(1,)+(0,)*(dim-1)
    if model=='D':
        return [(0,0,right,1),(1,1,left,1)]
    if model=='F':
        return [(0,0,hop,1) for hop in offsets(dim)]
    records=[(0,1,zero,1),(0,1,right,-1)]
    factor=[(zero,1)]+[(hop,.2) for hop in offsets(dim)]
    if model=='H2':
        for hop,val in factor:
            records.extend([(1,0,hop,val),(1,0,tuple(np.add(hop,left)),-val)])
    elif model=='H3':
        records.extend([(1,2,zero,1),(1,2,left,-1)])
        records.extend((2,0,hop,val) for hop,val in factor)
    else:
        raise ValueError(model)
    return records

def radius(site,shape):
    if shape=='square':
        return max(map(abs,site))
    if shape in ('diamond','octa'):
        return sum(map(abs,site))
    if shape=='disk':
        return math.sqrt(sum(val*val for val in site))
    if shape=='tilt':
        xx,yy=site
        return max(abs(xx+math.sqrt(2)*yy),abs(yy-math.sqrt(2)*xx))/math.sqrt(3)
    raise ValueError(shape)

def geometry(model,shape,size):
    dim=3 if model=='H3' else 2
    bound=math.ceil(size*math.sqrt(2)) if shape=='tilt' else size
    sites=[point for point in itertools.product(range(-bound,bound+1),repeat=dim)
           if radius(point,shape)<=size]
    index={point:idx for idx,point in enumerate(sites)}
    bands={'D':2,'F':1,'H2':2,'H3':3}[model]
    clean=np.zeros((bands*len(sites),)*2,dtype=np.complex128)
    noise=[]
    shifts=terms(model)
    local=list(itertools.product(range(-1,2),repeat=dim))
    for idx,target in enumerate(sites):
        for row,col,hop,val in shifts:
            source=tuple(aa-bb for aa,bb in zip(target,hop))
            if source in index:
                clean[bands*idx+row,bands*index[source]+col]+=val
        for hop in local:
            source=tuple(aa-bb for aa,bb in zip(target,hop))
            if source in index:
                dist=size-min(radius(target,shape),radius(source,shape))
                noise.extend((bands*idx+ii,bands*index[source]+jj,dist)
                             for ii in range(bands) for jj in range(bands))
    return clean,np.array(noise).T,len(sites)

def policies(model,size):
    result=[('clean',-1,0)]
    if model=='D':
        result.append(('diagonal',2,1))
    result.extend([('fixed',2,1),('sqrt',math.sqrt(size)+1,1),
                   ('wide',size**.75+1,1),('bulk',size+1,1),
                   ('bulk2',size+1,2)])
    return result

def matrix(clean,noise,policy,size,seed):
    label,width,beta=policy
    rows,cols,depths=noise
    rng=np.random.Generator(np.random.PCG64(seed))
    draws=np.exp(2j*np.pi*rng.random(len(rows)))
    mask=depths<width
    if label=='diagonal':
        mask&=(rows==cols)
    row=rows[mask].astype(int)
    col=cols[mask].astype(int)
    sample=clean.copy()
    sample[row,col]+=draws[mask]*size**(-float(beta))
    return sample,int(mask.sum())

def tests():
    for model in ['D','F','H2','H3']:
        shape='octa' if model=='H3' else 'diamond'
        mat,noise,cells=geometry(model,shape,2)
        assert np.isfinite(mat).all()
        if model=='D':
            assert not np.any(np.linalg.matrix_power(mat,5))
            assert abs(np.linalg.slogdet(mat-(.4+.3j)*np.eye(len(mat)))[1]/cells-2*math.log(.5))<1e-10
        altered,count=matrix(mat,noise,('bulk',3,1),2,31)
        assert count>0 and np.count_nonzero(mat!=altered)==count

def energies(model):
    return {'F':[.5+.25j,4.+0j,0j],'D':[.4+.3j,1.+0j],
            'H2':[0j,.25+.12j],'H3':[0j,.25+.12j]}[model]

def case_id(model,shape,size,rep):
    name=f'{model}-{shape}-{size}-{rep}'
    return int.from_bytes(hashlib.sha256(name.encode()).digest()[:8],byteorder='little')

def compute_case(torch,model,shape,size,rep,output):
    from scipy.linalg import schur
    clean,noise,cells=geometry(model,shape,size)
    seed=case_id(model,shape,size,rep)
    dim=len(clean)
    identity=torch.eye(dim,device='cuda',dtype=torch.complex128)
    plan=policies(model,size)
    for start in range(0,len(plan),3):
        block=plan[start:start+3]
        batch=[matrix(clean,noise,policy,size,seed) for policy in block]
        gpu=torch.as_tensor(np.stack([mat for mat,_ in batch]),device='cuda')
        values=[]
        for energy in energies(model):
            sign,logs=torch.linalg.slogdet(gpu-identity[None,:,:]*energy)
            values.append((logs/cells).cpu().numpy())
        for idx,((mat,edges),policy) in enumerate(zip(batch,block)):
            row=dict(model=model,shape=shape,L=size,ncells=cells,dim=dim,rep=rep,
                     policy=policy[0],width=policy[1],exponent=policy[2],entries=edges,seed=seed)
            row['potential']=[float(vec[idx]) if np.isfinite(vec[idx]) else None for vec in values]
            if rep==0 and dim<=245:
                ref=np.linalg.slogdet(mat-np.eye(dim)*energies(model)[0])[1]/cells
                row['cpu_lu']=float(ref) if np.isfinite(ref) else None
                tri,_=schur(mat,output='complex',check_finite=True)
                eig=np.diag(tri)
                row['schur']=[[float(val.real),float(val.imag)] for val in eig]
                row['schur_radial_mean']=float(abs(eig).mean())
                # Different paths for small matrices, depending on the installed CUDA solver.
                vals=torch.linalg.eigvals(gpu[idx]).cpu().numpy()
                row['torch_radial_mean']=float(abs(vals).mean())
            output.write(json.dumps(row,allow_nan=False)+'\n')
    print(model,shape,size,rep,dim,flush=True)

def main():
    tests()
    if '--test' in sys.argv:
        print('small deterministic controls passed')
        return
    import torch
    from threadpoolctl import threadpool_limits
    if not torch.cuda.is_available():
        raise RuntimeError('This batch requires CUDA')
    target=Path(os.environ['COLAB_OUTPUT_DIR'])
    target.mkdir(exist_ok=True,parents=True)
    meta=dict(gpu=torch.cuda.get_device_name(),torch=torch.__version__,cuda=torch.version.cuda,
              numpy=np.__version__,energy={key:[[z.real,z.imag] for z in energies(key)]
                                         for key in ['F','D','H2','H3']})
    print(meta,flush=True)
    (target/'meta.json').write_text(json.dumps(meta))
    runs=[('F',shape,[5,9,14,19,23]) for shape in ['diamond','square','disk']]
    runs.extend([('D','square',[4,7,11,14,17]),('H2','tilt',[4,7,11,14,17]),
                 ('H3','octa',[3,4,5,6,8])])
    with threadpool_limits(limits=1), (target/'sweep.jsonl').open('w') as out:
        for rep in range(3):
            for model,shape,sizes in runs:
                for size in sizes:
                    compute_case(torch,model,shape,size,rep,out)
                    out.flush()
    torch.cuda.synchronize()
    print('completed',torch.cuda.max_memory_allocated())

if __name__=='__main__':
    main()
