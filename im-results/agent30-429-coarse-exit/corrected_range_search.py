"""Exact rational interval searches for corrected and original quadratics.
A residual frontier is inconclusive; it is not a resonance witness.
"""
import argparse
from fractions import Fraction

def separate(T,L,U,b,max_depth):
    front=[(1,1)]
    gap=None
    nodes=0
    R=4**b if b is not None else None
    if R is not None:
        assert b>=3 and U<=17*T
    for d in range(max_depth+1):
        t=4**d
        nxt=[]
        for p,q in front:
            nodes+=1
            if R is None:
                lo=162*T*p*p-3*U*t*(3*q+1)
                hi=18*T*(3*p+1)**2-9*L*t*q
                den=9*t*t*T
            else:
                # G=18*x^2-2*(c/A)^2*x/R-(c/A)*y, increasing
                # in x>=1, decreasing in c/A and y.
                lo=162*T*T*R*p*p-18*U*U*t*p-3*U*T*R*t*(3*q+1)
                hi=18*T*T*R*(3*p+1)**2-6*L*L*t*(3*p+1)-9*L*T*R*t*q
                den=9*t*t*T*T*R
            if lo>0 or hi<0:
                z=Fraction(max(lo,-hi),den)
                gap=z if gap is None else min(gap,z)
            else:
                nxt.extend((4*p+i,4*q+j) for i in (0,1) for j in (0,1))
        if not nxt:
            return d,gap,nodes
        if len(nxt)>50000:
            return None,None,nodes
        front=nxt
    return None,None,nodes

def find_cylinders(b,fmax,dmax):
    pending=[1]
    certs=[]
    for f in range(fmax+1):
        T=4**f
        nxt=[]
        for p in pending:
            d,g,n=separate(T,12*p,12*p+4,b,dmax)
            if d is not None:
                r=0
                # Original Lean checker uses a gap multiplied by T.
                scaled=g*T if b is None else g
                while Fraction(1,4**r)>scaled:
                    r+=1
                certs.append((f,p,d,r,n))
            else:
                nxt.extend((4*p,4*p+1))
        pending=nxt
    return certs

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fmax",type=int,default=10)
    parser.add_argument("--dmax",type=int,default=12)
    parser.add_argument("--b",nargs="*",type=int,default=[3,4,5,6,7,8])
    args=parser.parse_args()
    for b in [None]+args.b:
        a=find_cylinders(b,args.fmax,args.dmax)
        covered=sum(2**(args.fmax-z[0]) for z in a)
        print(b,len(a),covered,2**args.fmax-covered,flush=True)
        print(a,flush=True)
        if b is not None:
            thresholds=[]
            for f,p,d,r,n in a:
                k=f
                while (2*k+b<d or 3*k+2*b-2<d or
                       100*(6100*k+1300*b+8800)>243*4**(k+b) or
                       8*(6100*k+1300*b+8800)*4**r>=81*4**(k+b)):
                    k+=1
                thresholds.append((f,p,d,r,k))
            print("thresholds",thresholds,flush=True)
            print("min/max k",min(z[4] for z in thresholds),max(z[4] for z in thresholds),flush=True)
