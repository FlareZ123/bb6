#!/usr/bin/env python3
"""Separated F321 feeder candidates. Exact integer arithmetic, no 2**(24*k+21).
This is a research roster, not a reachability certificate or a decider.
See LongParametricSource.lean and TerminalLongFilters.lean.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
import json

def v2(x):
    if not x:
        raise ValueError("valuation of zero")
    return (abs(x) & -abs(x)).bit_length()-1

def words(b):
    def go(rem, w, q, cost, f):
        if not rem:
            if w.endswith("H") and w.count("H")%6 == 4:
                yield w,q,f
            return
        if rem>=1:
            yield from go(rem-1,w+"H",2*q+1,cost+1,2*f-cost+1)
        if rem>=2:
            yield from go(rem-2,w+"F",4*q,cost+6,4*f)
    if b>=1:
        yield from go(b-1,"H",1,1,1)

@dataclass(frozen=True)
class Candidate:
    w: str
    b: int
    q: int
    f: int
    C: int
    g: int
    e: int
    delta: int  # -1 denotes no-terminal-F C5 low branch
    alpha: int
    r: int
    k: int

def choices(bmax,gmax,emax):
    for b in range(4,bmax+1,2):
        for w,q,f in words(b):
            for g in range(gmax+1):
                G=1<<(2*g)
                for C in (5,8):
                    if g==0:
                        if b<6: continue
                        delta=-1 if C==5 else 1
                        alpha=2*(16+35*q) if C==5 else 4*(2+7*q)
                    else:
                        c0=16+7*C*G*q
                        val=v2(c0)
                        # delta is positive odd; alpha even, not divisible 8.
                        delta=val-1 if val%2==0 else val-2
                        if delta<1: continue
                        alpha=c0>>delta
                    for e in range(12*G*q+1,emax+1):
                        den=14*(e-12*G*q)
                        const=7*b*e+14*g-7*delta+29+28*G*f
                        coef=4*G*alpha
                        # Both exact families are this equation, including delta=-1.
                        # Mod 7 and denominator divisibility before constructing q**e.
                        if (G*alpha*pow(q,e,7)-2)%7: continue
                        if (coef*pow(q,e,den)-const)%den: continue
                        qe=pow(q,e)
                        r=(coef*qe-const)//den
                        if r<2: continue
                        n=b+2*r
                        m=n*e+2*g-delta
                        if m<21 or (m-21)%24: continue
                        k=(m-21)//24
                        M=m-2*g
                        t,s=divmod(M,n)
                        if delta==-1:
                            if (t,s)!=(e,1): continue
                        elif t!=e-1 or s!=n-delta: continue
                        j=k.bit_length()
                        E=7+2*g+b*(t+1)
                        if n<b+max(j+12,E)+1+E+2: continue
                        if (42*k+44)%G: continue
                        if (42*k+44)//G+7*f != 42*r*q+alpha*qe: continue
                        yield Candidate(w,b,q,f,C,g,e,delta,alpha,r,k)

# A sparse integer polynomial at Y=2**n, represented by exponent->coefficient.
def add(*ps):
    out={}
    for p in ps:
        for i,a in p.items(): out[i]=out.get(i,0)+a
    return {i:a for i,a in out.items() if a}

def mul(p,c):
    return {i:a*c for i,a in p.items() if a*c}

def sub(p,q):
    return add(p,mul(q,-1))

def shift(p,k):
    return {i+k:a for i,a in p.items()}

def exact_div(p,d):
    assert all(a%d==0 for a in p.values())
    return {i:a//d for i,a in p.items()}

def evaluate(p,n):
    if p and n*max(p)>2_000_000:
        raise ArithmeticError("uncompressed evaluation would exceed bit cap")
    return sum(a<<(n*i) for i,a in p.items())

def sign(p,n):
    if not p: return 0
    lead=p[max(p)]
    # If Y > sum |coefficients|, the leading term dominates all lower terms.
    if n>=sum(abs(a) for a in p.values()).bit_length():
        return (lead>0)-(lead<0)
    x=evaluate(p,n)
    return (x>0)-(x<0)

def residue(p,n,mod):
    Y=pow(2,n,mod)
    # Horner avoids a separate exponentiation per term.
    acc=0
    for i in range(max(p,default=0),-1,-1):
        acc=(acc*Y+p.get(i,0))%mod
    return acc

def qmod(p,n,D,mod):
    z=residue(p,n,D*mod)
    if z%D: raise ArithmeticError("nonintegral coordinate")
    return z//D

def qv2(p,n,D):
    if not p: raise ValueError("valuation of zero polynomial")
    i=min(p); a=p[i]
    # Other terms are divisible by 2**((i+1)*n).
    val=i*n+v2(a) if v2(a)<n else v2(evaluate(p,n))
    return val-v2(D)

def verify(c):
    w,b,q,f,C,g,e,delta,alpha,r,k=(c.w,c.b,c.q,c.f,c.C,c.g,c.e,c.delta,c.alpha,c.r,c.k)
    n=b+2*r; m=24*k+21; G=1<<(2*g)
    D=7*(1<<(b+max(delta,0)))
    # U = alpha/7 * geometric sum, W = C*P.
    U={}
    coeff=(D//7)*alpha
    for i in range(e):
        U[e-1-i]=coeff
        coeff*=q
    P={e:(D*G*(2 if delta==-1 else 1))//(1<<max(delta,0))}
    W=mul(P,C); B=add(U,W)
    if residue(U,n,D): return "nonintegral U",None
    anchor=sub(B,{0:D*(m+5)})
    if sign(sub(anchor,{0:8*D}),n)<=0: return "small anchor",None
    A8=qmod(anchor,n,D,8)
    if C==5:
        v=qv2(anchor,n,D)
        if v<2 or v%2: return "phase2 valuation",v
    else:
        if A8 not in (0,2): return "phase1 residue",A8
        if A8==2:
            v=qv2(sub(anchor,{0:2*D}),n,D)
            if v<3 or v%2!=1: return "Equal valuation",v
        else: v=qv2(anchor,n,D)
    # All High guards in the leading block follow from U>=2: in reverse
    # a High increases U by V/2-1 with V/2>=4.
    if sign(sub(U,{0:2*D}),n)<0: return "leading H",None
    # All r Far guards follow from the last: 4^i U rises by at least 6
    # per step while the shifted rank grows by exactly 6.
    UR=exact_div(shift(U,1),1<<b)
    if sign(sub(add(B,{0:6*(r-1)*D}),UR),n)<0:
        return "initial F",None
    U=UR; V=sub(add(B,{0:6*r*D}),U)
    for letter in w:
        if letter=="H":
            if sign(sub(sub(U,V),{0:D}),n)<0: return "core H",None
            U,V=add(sub(U,V),{0:D}),mul(V,2)
        else:
            if sign(sub(V,mul(U,3)),n)<0: return "core F",None
            U,V=mul(U,4),add(sub(V,mul(U,3)),{0:6*D})
    if g:
        UG=mul(U,G)
        if sign(sub(add(U,V,{0:6*(g-1)*D}),UG),n)<0:
            return "terminal F",None
        U,V=UG,sub(add(U,V,{0:6*g*D}),UG)
    if sign(sub(sub(V,U),{0:2*D}),n)<0: return "middle low",None
    if sign(sub(sub(mul(U,3),V),{0:2*D}),n)<0: return "middle high",None
    if qmod(sub(V,U),n,D,2): return "middle parity",None
    if sign(sub(add(mul(U,7),{0:D*(42*k+44)}),mul(P,16)),n):
        return "wrong target",None
    return "legal feeder; root reachability unproved",v

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--bmax",type=int,default=8)
    parser.add_argument("--gmax",type=int,default=1)
    parser.add_argument("--emax",type=int,default=10000)
    parser.add_argument("--limit",type=int,default=10)
    parser.add_argument("--exact",action="store_true",help="include exact r,k in hexadecimal")
    args=parser.parse_args()
    from collections import Counter
    counts=Counter()
    for c in choices(args.bmax,args.gmax,args.emax):
        status,v=verify(c); counts[status]+=1
        if status.startswith("legal") and counts[status]<=args.limit:
            record={k:getattr(c,k) for k in ("w","b","q","f","C","g","e","delta","alpha")}
            record.update(r_bits=c.r.bit_length(),k_bits=c.k.bit_length(),root_v2=v,status=status)
            if args.exact: record.update(r_hex=hex(c.r),k_hex=hex(c.k))
            print(json.dumps(record))
    print(json.dumps({"bounds":vars(args),"counts":counts},sort_keys=True))

if __name__=="__main__":
    main()
