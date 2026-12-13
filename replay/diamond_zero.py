#!/usr/bin/env python3
"""20261213__14::23 ET. Exact zero-block diagnostics."""
# version 0.10 — Use exact integer characteristic polynomials and kernel dimensions at zero.
import os
import sys
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from sweep import geometry
from flint import fmpz_mat

def inspect(size):
    clean,_,cells=geometry('F','diamond',size)
    matrix=fmpz_mat(clean.real.astype(int).tolist())
    poly=matrix.charpoly()
    mult=next(index for index,value in enumerate(poly.coeffs()) if value)
    powers=[]
    power=matrix
    for degree in range(1,mult+1):
        powers.append(cells-power.rank())
        if powers[-1]==mult:
            break
        power*=matrix
    assert powers[-1]==mult
    return dict(radius=size,dimension=cells,multiplicity=mult,kernel_dims=powers,
                coefficients=[str(aa) for aa in poly.coeffs()])

def main():
    with ProcessPoolExecutor(max_workers=int(os.environ['REPLAY_THREADS'])) as pool:
        records=list(pool.map(inspect,[5,9]))
    for record in records:
        print(record['dimension'],record['multiplicity'],record['kernel_dims'])
    if '--test' not in sys.argv:
        Path('diamond_zero.json').write_text(json.dumps(records))

if __name__=='__main__':
    main()
