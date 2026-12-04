#!/usr/bin/env python3
"""Independent finite regressions for exact local collision shield formulas."""
import itertools
from recursive_budget import cat,pair,pack,drop
from deficit_budget import Fd,Gd,pa
A=lambda n:pair(0,2,n)
P=pack((0,0,2));B=pair(2,2,1)
def strip(w):return drop(w,2*pa(w))
def pword(xs,end):return cat(*[q for x in xs for q in (P,A(x))],end)
def resolve(xs,core,j):
    if not xs:
        Z,k,*_=Fd(core,j);assert k==j
        w,c,*_=Fd(cat(2,B,strip(Z)),None)
        return w,c,True
    g=xs[0];q,d=divmod(j,4)
    W=pword(xs[1:],core)
    Z,k,*_=Fd(W,q);assert k==q
    V=strip(Z);e=g-q+pa(Z);assert e>=3
    w,c,L,S,D=Fd(V,None);p=pa(w);U=strip(w)
    if d==0:return cat(A(3+2*c),B,A(e+1-c+p),U),6+4*c,False
    pref=calls=0
    if d==2:pref,calls,e=7,14,e-2
    if d==3:pref,calls,e=5,10,e-2
    if c:return cat(A(pref+2*c+1),B,A(e-c+1+p),U),calls+4*c+2,False
    return cat(A(pref),B,B,A(e),V),calls,False
def main():
    n=0
    for core in [pack((0,0,3)),pack((0,0,2,0)),pack((0,3))]:
        for s in range(5):
            gs=[]
            for _ in range(s):
                _,c,L,S,D=Fd(pword(gs,core),None)
                gs.insert(0,max(3,D+3)+2)
            W=pword(gs,core);c=Fd(W,None)[1]
            for j in range(c+1):
                v,k,*_=Fd(W,j);assert k==j
                q,h,*_=Fd(cat(2,B,strip(v)),None)
                z,k2,reach=resolve(gs,core,j)
                assert q==z and h==k2
                assert reach==(s==0);n+=1
            Fd.cache_clear();Gd.cache_clear()
    print("shield cases",n)
    assert n==2387
if __name__=="__main__":main()
