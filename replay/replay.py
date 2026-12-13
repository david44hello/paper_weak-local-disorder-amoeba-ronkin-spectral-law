#!/usr/bin/env python3
"""Finite-section benchmark replay, 20261213__14::26 ET."""
# version 0.10 — CPU-only reproduction of reference tables, enclosures, minors and negative controls.
import argparse
import hashlib
import os
import sys
import shutil
import subprocess
import json
from pathlib import Path

def verify_files(root):
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest,filename=line.split('  ',1)
        if hashlib.sha256((root/filename).read_bytes()).hexdigest()!=digest:
            raise ValueError('SHA-256 mismatch: '+filename)

def main():
    if not __debug__:
        raise RuntimeError('Run without Python optimization so numerical assertions are active.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--test',action='store_true')
    args=parser.parse_args()
    if not 1<=args.workers<=128:
        raise ValueError('choose 1 to 128 workers')
    root=Path(__file__).resolve().parent
    verify_files(root)
    reference=root/'reference'
    output=args.out.resolve()
    output.mkdir(exist_ok=False)
    env=dict(os.environ,REPLAY_THREADS=str(args.workers),OPENBLAS_NUM_THREADS='1',
             OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    shutil.copyfile(reference/'sweep.jsonl',output/'sweep.jsonl')
    for name in ['sweep','ronkin','coefficient','diamond_zero','inspect_sweep']:
        cmd=[sys.executable,str(root/(name+'.py'))]
        if args.test or name=='sweep':
            cmd.append('--test')
        subprocess.run(cmd,cwd=output,env=env,check=True)
    if args.test:
        print('Input hashes and code controls passed.')
        return
    for filename in ['potentials.json','diamond_zero.json','summary.csv']:
        if (output/filename).read_bytes()!=(reference/filename).read_bytes():
            raise ValueError('reference differences: '+filename)
    records=sorted((output/'integer').glob('*.json'))
    assert len(records)==20
    for fresh in records:
        if fresh.read_bytes()!=(reference/'integer'/fresh.name).read_bytes():
            raise ValueError('matching or coefficient differs: '+fresh.name)
    result=json.loads((output/'summary.json').read_text())
    assert result['replays']==204 and result['count']==555 and result['replay_max']<1e-9
    assert result['nulls']==42 and result['cpu_checks']==43
    print('VERIFIED 20 matched identities, 20 negative controls, 7 anchors, 2 exact spectra diagnostics, 555 records and 204 CPU replays.')

if __name__=='__main__':
    main()

