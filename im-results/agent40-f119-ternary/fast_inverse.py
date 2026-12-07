#!/usr/bin/env python3
"""Exact CRT/linear-lift affine inverse expansion for F119.

Cross-check the previous full relative-period enumeration through depth 6.
Beyond that, work is proportional to the coarse orbit (<=2*(h+1))
rather than the full period; results remain arithmetic discovery until the
corresponding FastReady and original-source Lean gates pass.
"""
import argparse
from collections import Counter
from math import gcd
from time import monotonic
from inverse_tree_enumeration import INITIAL, children, high_cut

def fast_children(n, metrics=None):
    D,C,s,a,L=n
    assert pow(3,L,D)==1
    out=[]
    for h in range(high_cut(D,C)):
        p=3**h
        M=3*p+1
        m=D*M
        d=gcd(D,M)
        ell=m//d
        assert ell%d==0
        g=pow(3,L,m)
        v=pow(3,a+s,m)
        orbit={}
        w0=v%ell
        gg=g%ell
        while w0 not in orbit:
            orbit[w0]=len(orbit)
            w0=w0*gg%ell
        q0=len(orbit)
        assert q0<=2*(h+1)
        B=pow(g,q0,m)
        assert B%ell==1
        b=(B-1)//ell
        e=gcd(b,d)
        Q=d//e
        period=q0*Q
        if metrics is not None:
            metrics["h_branches"]+=1
            metrics["slow_scan"]+=period
            metrics["fast_scan"]+=q0
            metrics["max_period"]=max(metrics["max_period"],period)
            metrics["max_lift"]=max(metrics["max_lift"],Q)
        for r in (1,2):
            Hr=h+3+(r==2)
            w=(C+D*(p*r+Hr))%m
            if w%ell not in orbit:
                continue
            j0=orbit[w%ell]
            vj=v*pow(g,j0,m)%m
            assert (w+m-vj)%ell==0
            delta=(w+m-vj)//ell
            c=vj*b%d
            assert gcd(c,d)==e
            if delta%e:
                continue
            i=0 if Q==1 else (delta//e)*pow(c//e,-1,Q)%Q
            j=j0+q0*i
            assert j<period and v*pow(g,j,m)%m==w
            out.append((m,p*(3*C+D*(3*Hr-r)),s+h+1,a+L*j,L*period))
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth",type=int,default=10)
    parser.add_argument("--cross-check-through",type=int,default=6)
    args=parser.parse_args()
    fs=INITIAL
    met=Counter()
    for depth in range(3,args.depth+1):
        start=monotonic()
        nxt=[]
        for f in fs:
            g=fast_children(f,met)
            if depth<=args.cross_check_through:
                assert g==children(f), f
            nxt.extend(g)
        fs=nxt
        min_k=min((a if a>=39 else a+((39-a+L-1)//L)*L for _,_,_,a,L in fs),default=None)
        print(depth,len(fs),min_k,round(monotonic()-start,3),dict(met),flush=True)

if __name__=="__main__":
    main()
