#!/usr/bin/env python3
"""Exact proposed E0 return formulas for Raw0 1RC leaves 31101/31337.
The formulas have a local transition derivation, and are tested against the
literal primitive interpreter. Not an all-time safety certificate.
"""
import random,re,argparse
A,B="111","011"
TABLES={31101:"1RB0RC0LA---1LD1RF1LE0LD1RC0LA1RE1RA",31337:"1RB0RC0LA---1LD1RF1LE0LD1RC1LE1RE1RA"}

def pop_to_B(L):
    j=len(L)-1
    while j>=0 and L[j]==A:j-=1
    return L[:max(0,j)],len(L)-1-j,j>=0

def scan(L,offset,variant):
    # E starts at 3*len(L)+offset; the right terminal run is counted separately.
    k=len(L);p=3*k+offset
    for j in range(k-1,-1,-1):
        if L[j]==B and (variant==31337 or (p-3*j)%2==0):
            return L[:j],3*(k-j)-1
    return [],3*k+(int(p%2==0) if variant==31101 else 0)

def macro(L,n,tail,variant):
    """L: list of A/B blocks, empty or starts A; R = 0 1^n (0^g 1^m)*.
    Return new (L,n,tail) at E0, or None iff B1 is queried before next E0.
    All gaps and marker-run lengths strictly positive; implicit infinite zero padding.
    """
    g,m=tail[0] if tail else (None,None);rest=tail[1:] if tail else []
    if n==0:
        pre,t,b=pop_to_B(L)
        if b:
            gap=3*(t+1)
            lp,nn=scan(pre,-1,variant);nn+=1
        else:
            gap=3*t+1;lp=[];nn=1
        if g==1:return lp,nn,[(gap,m+1)]+rest
        return lp,nn,[(gap,1)]+([(g-1,m)]+rest if g is not None else [])
    k,r=divmod(n,3)
    if r==1:
        L1=L+[A]+[B]*k
        if g is None:return L1,0,[]
        if g==2:return L1,m,rest
        if g>=3:return L1,0,[(g-2,m)]+rest
        lp,nn=scan(L1,0,variant)
        return lp,nn+m,rest
    L1=L+[A]+[B]*(k-1 if r==0 else k)
    need=1 if r==0 else 2
    if g is not None and g<need:return None
    lp,nn=scan(L1,-1,variant);nn+=2
    if g is None:return lp,nn,[]
    if g==need:return lp,nn+m,rest
    return lp,nn,[(g-need,m)]+rest

def to_right(n,tail):
    return "0"+"1"*n+"".join("0"*g+"1"*m for g,m in tail)
def from_right(R):
    s=R[1:].rstrip("0");n=len(s)-len(s.lstrip("1"))
    rr=[len(x.group()) for x in re.finditer("0+|1+",s[n:])]
    return n,list(zip(rr[::2],rr[1::2]))
def primitive(L,n,tail,variant):
    t=TABLES[variant];M=[t[i:i+3] for i in range(0,36,3)]
    l="".join(L);r=to_right(n,tail)
    tape={i-len(l) for i,x in enumerate(l+r) if x=="1"}
    q,h=4,0
    for i in range(100000):
        if i and q==4 and h not in tape:
            lo=min(tape|{h});hi=max(tape|{h})
            l="".join("1" if j in tape else "0" for j in range(lo,h))
            r="".join("1" if j in tape else "0" for j in range(h,hi+1))
            nn,ta=from_right(r)
            return [l[i:i+3] for i in range(0,len(l),3)],nn,ta
        a=int(h in tape);mv=M[2*q+a]
        if mv=="---":
            assert (q,a)==(1,1)
            return None
        if mv[0]=="1":tape.add(h)
        else:tape.discard(h)
        q=ord(mv[2])-65;h+=1 if mv[1]=="R" else -1
    raise RuntimeError("primitive comparison cap")

def test(samples):
    rng=random.Random(23)
    for variant in TABLES:
        for i in range(samples):
            L=[A]+rng.choices([A,B],k=rng.randrange(10)) if rng.random()<.8 else []
            n=rng.randrange(30)
            tail=[(rng.randrange(1,20),rng.randrange(1,6)) for _ in range(rng.randrange(6))]
            assert macro(L,n,tail,variant)==primitive(L,n,tail,variant),(variant,L,n,tail)
        print(variant,samples,"exact macro/primitive comparisons passed")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--samples",type=int,default=10000)
    test(p.parse_args().samples)
