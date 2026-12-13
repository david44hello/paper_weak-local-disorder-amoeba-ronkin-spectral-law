#!/usr/bin/env python3
"""20261213__14::20 ET. Check and summarize finite observations."""
# version 0.10 — Validate all case keys, CPU-GPU checks, small spectra, and ordered convergence tables.
import os
import json
import math
import sys
from statistics import mean
from pathlib import Path
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from sweep import geometry,matrix,policies,energies,case_id

def reference(row):
    model,shape,size,rep=[row[key] for key in ('model','shape','L','rep')]
    assert case_id(model,shape,size,rep)==row['seed']
    plan={policy[0]:policy for policy in policies(model,size)}
    policy=plan[row['policy']]
    assert (row['width'],row['exponent'])==policy[1:]
    clean,noise,cells=geometry(model,shape,size)
    sample,count=matrix(clean,noise,policy,size,row['seed'])
    assert cells==row['ncells'] and count==row['entries']
    sign,log=np.linalg.slogdet(sample-energies(model)[0]*np.eye(len(clean)))
    assert row['potential'][0] is not None and sign!=0
    return abs(log/cells-row['potential'][0])

def main():
    rows=[json.loads(row) for row in Path('sweep.jsonl').read_text().splitlines()]
    cases=[('F',shape,[5,9,14,19,23]) for shape in ['diamond','square','disk']]
    cases.extend([('D','square',[4,7,11,14,17]),('H2','tilt',[4,7,11,14,17]),
                  ('H3','octa',[3,4,5,6,8])])
    needed={(model,shape,size,rep,policy[0]) for model,shape,sizes in cases for size in sizes
            for rep in range(3) for policy in policies(model,size)}
    keys={(row['model'],row['shape'],row['L'],row['rep'],row['policy']) for row in rows}
    assert keys==needed and len(keys)==len(rows)
    if '--test' in sys.argv:
        return
    compare=[row for row in rows if row['dim']<=245 or (row['rep']==0 and row['dim']>=1050)]
    with ProcessPoolExecutor(max_workers=int(os.environ['REPLAY_THREADS'])) as pool:
        diffs=list(pool.map(reference,compare,chunksize=3))
    buckets=defaultdict(list)
    cpu=[]
    eig=[]
    for row in rows:
        vals=row['potential']
        assert len(vals)==len(energies(row['model']))
        if 'schur' in row:
            cpu.append(abs(row['cpu_lu']-vals[0]))
            eig.append(abs(row['torch_radial_mean']-row['schur_radial_mean']))
        buckets[row['model'],row['shape'],row['L'],row['policy']].append(vals[0])
    result=dict(count=len(rows),dimension=max(row['dim'] for row in rows),cpu_checks=len(cpu),
                cpu_max=max(cpu),eig_max=max(eig),replays=len(compare),replay_max=max(diffs),
                worst_replay=[compare[diffs.index(max(diffs))][key] for key in ('model','shape','L','rep','policy')],
                nulls=sum(val is None for row in rows for val in row['potential']))
    print(result)
    table=['model,shape,L,policy,min,mean,max']
    for model,shape,sizes in cases:
        print(model,shape)
        for size in sizes:
            summary=[]
            for policy in policies(model,size):
                vals=buckets[model,shape,size,policy[0]]
                assert len(vals)==3
                summary.append(round(mean(vals),6))
                table.append(','.join(map(str,[model,shape,size,policy[0],min(vals),mean(vals),max(vals)])))
            print(size,summary)
    Path('summary.json').write_text(json.dumps(result,indent=2))
    Path('summary.csv').write_text('\n'.join(table)+'\n')

if __name__=='__main__':
    main()
