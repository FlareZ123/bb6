#!/usr/bin/env python3
"""Tail-pop certificates for fixed dimensions, arbitrary independent large gaps."""
import argparse
from recursive_budget import kind
from symbolic_cycle import Sym,word,gaps
from cycle15_general import formulas,advance,clear
def cert(r,b):
    lb,*_=formulas(r)
    xs=[Sym.var(i,lo) for i,lo in enumerate(lb[:-1])]+[b]
    w=word(xs);marks=[];clock=returns=0
    try:
        for i in range(b+3):
            marks.append(kind(w))
            w,k,c=advance(w)
            assert w is not None
            returns+=k;clock+=c
        assert marks==["odd3"]*(b+1)+["stop3","odd2"],marks
        assert kind(w)=="odd3"
        g=gaps(w);assert g is not None
        expected=[xs[i]-(4*b+6)*4**(r-2-i) for i in range(1,r-1)]
        assert g[-(r-2):]==expected
        return g[:len(g)-(r-2)],returns,clock
    finally:clear()
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("dimensions",nargs="*",type=int,default=[7,8,9,10,14,20])
    a=p.parse_args()
    for r in a.dimensions:
        for b in range(17):cert(r,b)
        print("certified tail pop, r",r,"all b=0..16",flush=True)
