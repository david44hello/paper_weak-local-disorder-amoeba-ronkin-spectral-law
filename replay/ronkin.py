#!/usr/bin/env python3
"""20261213__14::18 ET | Directed-rounding potential enclosures."""
# version 0.10 — One-angle interval quadrature and independent constant-term power series anchors.
import os
import sys
import math
import json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from flint import arb, acb, ctx

def unit(angle):
    return acb(angle.cos(),angle.sin())

def jensen(angle,energy):
    # product of the roots of z2^2+(z1-E)z2+1/z1 has modulus 1.
    # Rotate them by sqrt(z1) to make their product exactly 1.
    ell=(energy-unit(angle))*unit(angle/2)
    arg=(abs(ell+2)+abs(ell-2))/4
    if arg>1:
        result=arg.acosh()
    else:
        top=arg.upper()
        if top<1:
            raise ArithmeticError('ellipse cannot be smaller than 1')
        result=arb(0).union(top.acosh())
    assert result.is_finite()
    return result

def integrate(job):
    start,end,count,kind=job
    ctx.prec=120
    lower,upper=arb(0),arb(0)
    step=2*arb.pi()/count
    energy=acb(0) if kind=='zero' else acb(arb(1)/2,arb(1)/4)
    for index in range(start,end):
        angle=step*arb(2*index+1,1)/2
        result=jensen(angle,energy)
        lower+=result.lower()
        upper+=result.upper()
    return kind,str(lower/count),str(upper/count)

def series(terms,base,sgn,count):
    # log(1 + s X / base) on the torus. Constant terms require equal counts.
    total=arb(0)
    for mult in range(1,1+count//terms):
        order=mult*terms
        number=math.factorial(order)//math.factorial(mult)**terms
        total-=arb(number)*(-sgn)**order/(order*base**order)
    ratio=arb(terms)/base
    err=ratio**(count+1)/((count+1)*(1-ratio))
    return total+arb(0,err.upper())

def bounds(value):
    assert value.is_finite()
    return dict(ball=str(value),lo=str(value.lower()),hi=str(value.upper()))

def main():
    ctx.prec=120
    assert jensen(arb(0),acb(0)).contains(0)
    assert abs(series(3,5,1,360))<1
    if '--test' in sys.argv:
        return
    path=Path('potentials.json')
    if path.exists():
        return
    count=2**19
    jobs=[(left,left+4096,count,kind) for kind in ('zero','probe')
          for left in range(0,count,4096)]
    sums={key:[arb(0),arb(0)] for key in ('zero','probe')}
    cache=Path('arb_jobs')
    cache.mkdir(exist_ok=True)
    with ProcessPoolExecutor(max_workers=int(os.environ['REPLAY_THREADS'])) as pool:
        missing=[job for job in jobs if not (cache/(job[3]+str(job[0])+'.json')).exists()]
        for job,result in zip(missing,pool.map(integrate,missing)):
            dest=cache/(job[3]+str(job[0])+'.json')
            tmp=dest.with_suffix('.tmp')
            tmp.write_text(json.dumps(result))
            tmp.replace(dest)
    for job in jobs:
        kind,low,high=json.loads((cache/(job[3]+str(job[0])+'.json')).read_text())
        sums[kind][0]+=arb(low)
        sums[kind][1]+=arb(high)
    records={}
    for kind,(low,high) in sums.items():
        assert high-low < .001
        records['F_'+kind]=bounds(low.union(high))
    assert arb(records['F_zero']['ball']).contains(arb('0.32306594721945'))
    records['F_4']=bounds(arb(4).log()+series(3,4,-1,360))
    records['H2_zero']=bounds(series(3,5,1,360))
    records['H3_zero']=bounds(series(4,5,1,360))
    records['D_probe']=bounds(arb(0))
    records['D_1']=bounds(arb(0))
    print(records)
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(dict(subintervals=count,precision=ctx.prec,records=records),indent=2))
    tmp.replace(path)

if __name__=='__main__':
    main()
