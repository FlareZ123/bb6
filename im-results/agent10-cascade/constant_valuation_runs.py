#!/usr/bin/env python3
"""Exact rational certificates for the constant-valuation run-length bound.

No numerical branch decision uses floating point. The all-a termination of the
cycle/trap search is proved in EventuallyConstantValuation.md. This program
constructs finite witnesses, not a simulator of the genuine blank orbit.
"""
from fractions import Fraction as F
from itertools import count
import argparse
import json

HALF, ONE = F(1,2), F(1)

def multiplier(a, delta):
    return F(3**a, 2**(a+1+delta))

def base_delta(a):
    return (3**a).bit_length() - 1 - a

def ideal(a, z):
    d = base_delta(a)
    y = multiplier(a,d)*(z+1)
    if y >= 1:
        d += 1
        y /= 2
    assert HALF <= y < ONE
    return y,d

def cycle(a, word):
    p,b = ONE,F(0)
    for d in word:
        m=multiplier(a,d)
        p,b=m*p,m*(b+1)
    if p >= 1:
        return None
    z0=b/(1-p)
    z=z0
    points=[]
    for d in word:
        if not HALF < z < ONE:
            return None
        y, actual=ideal(a,z)
        if actual!=d:
            return None
        points.append(z)
        z=y
    if z!=z0 or len(set(points))!=len(points):
        return None
    return points

def find_cycle(a):
    z=F(3,4)
    word=[]
    # The proved asymptotic periodicity ensures this unbounded search ends.
    for n in count(1):
        z,d=ideal(a,z)
        word.append(d)
        if n & (n-1):
            continue
        for p in range(1,n//2+1):
            w=word[-p:]
            if w==word[-2*p:-p]:
                pts=cycle(a,w)
                if pts is not None:
                    return w,pts

def merge(intervals):
    ans=[]
    for l,u in sorted(intervals):
        if ans and l<=ans[-1][1]:
            ans[-1]=(ans[-1][0],max(ans[-1][1],u))
        else:
            ans.append((l,u))
    return ans

def step_intervals(a, intervals, error):
    out=[]
    # The original-source level cap gives 0 <= delta <= a+1 at k>=4.
    for l,u in intervals:
        for d in range(a+2):
            m=multiplier(a,d)
            lo=max(HALF,m*(l+1)-error)
            hi=min(ONE,m*(u+1)+error)
            if lo<=hi:
                out.append((lo,hi))
    return merge(out)

def inside(intervals, pts, rad):
    return all(any(z-rad<l<=u<z+rad for z in pts) for l,u in intervals)

def trap(a, word, pts):
    # Choose a rational radius so each phase's intended branch is forced,
    # even with errors <= rad/16, and the next neighborhood is invariant.
    margins=[z-HALF for z in pts]+[ONE-z for z in pts]
    margins += [abs(x-y) for i,x in enumerate(pts) for y in pts[i+1:]]
    rad=min(margins)/8
    for z,d in zip(pts,word):
        m=multiplier(a,d)
        assert m<=F(2,3)
        target=m*(z+1)
        assert target in pts
        assert HALF<target-m*rad-rad/16 and target+m*rad+rad/16<ONE
        for dd in range(a+2):
            if dd==d: continue
            mm=multiplier(a,dd)
            assert mm*(z-rad+1)-rad/16>ONE or mm*(z+rad+1)+rad/16<HALF
    # Diagonal search terminates because the compact closed ideal relation
    # has a uniform entry time, and inclusion in the open trap is robust.
    for stage in count(1):
        eps=rad/(16*2**stage)
        intervals=[(HALF,ONE)]
        for T in range(1,2**stage+1):
            intervals=step_intervals(a,intervals,eps)
            if inside(intervals,pts,rad):
                return rad,eps,T

def block_coefficients(a, word):
    """P*x'=R*x+S*2^k+T*k+U, with k'=k+D."""
    H=0; R=1; S=T=U=D=0
    for d in word:
        r=3**a; P0=2**H
        R,S,T,U=(r*R,
                 r*(S+P0*2**(D+4)),
                 r*(T+2*P0),
                 r*(U+P0*(2*D+5)))
        H+=a+1; D+=d
    return 2**H,R,S,T,U,D

def height_bound(a, word):
    P,R,S,T,U,D=block_coefficients(a,word)
    G=2**D; Q=P*G-R
    alpha=F(S,Q); beta=F(T,P-R); gamma=(U-P*beta*D)/(P-R)
    # q=Q by the exact constant-valuation circular-gap theorem. Verify it
    # here, too, for the explicit computed cycle.
    assert (alpha/16).denominator==Q
    assert Q>(G-1)**2
    M=Q*(P-R)**2
    assert M%2 and all((M*x).denominator==1 for x in (alpha,beta,gamma))
    C=M*(16+abs(alpha)+abs(beta)+abs(gamma))
    # C <= 2^b; use a safe exact ceiling without logarithms.
    b=max(0,(C.numerator//C.denominator).bit_length())
    while C>2**b: b+=1
    assert C<=2**b
    return b

def certificate(a):
    assert a>=1
    w,pts=find_cycle(a)
    rad,eps,T=trap(a,w,pts)
    K=4
    while (2*F(3**a,2**(a+1))+2*K+3)/2**(K+4)>eps:
        K+=1
    # The source error envelope is strictly decreasing with k.
    b=max(height_bound(a,w[i:]+w[:i]) for i in range(len(w)))
    p=len(w)
    # For k>=K: total length <= k/(a+1)+C_high.
    C_high=2*T+2*p+(b+a)//(a+1)
    # For low starts, a>0 always advances the level; at most K steps
    # before entering [K,K+a], using the a+1 cap at high levels.
    # We report high-level bound separately; small levels can use a
    # finite source-band enumeration or the exact level cap there.
    return dict(a=a,period=p,increments=w,entry_steps=T,start_level=K,
                numerator_bits=b,additive_constant_high=C_high,
                radius=str(rad),error=str(eps))

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--max-a',type=int,default=50)
    ap.add_argument('--min-a',type=int,default=1); args=ap.parse_args()
    for a in range(args.min_a,args.max_a+1):
        print(json.dumps(certificate(a)),flush=True)

if __name__=='__main__':main()
