#!/usr/bin/env python3
"""Exact X-adic divide-and-conquer F368 return simulation."""
from functools import lru_cache
from time import perf_counter
import argparse, hashlib, random


def add4(w):
    t = w.lstrip('U')
    n = len(w)-len(t)
    assert t and t[0] in 'VBb'
    if t[0] == 'V': return 'U'*(n+1)+'B'+t[1:]
    if t[0] == 'B': return 'U'*(n+2)+'b'+t[1:]
    return 'U'*(n+1)+'V'+t[1:]


def pref(s,t): return None if t is None else s+t


@lru_cache(maxsize=100000)
def ev(p,w):
    # Exact four-call return grammar, M buffer eliminated for outputs.
    if w is None: return None
    i,q,out=0,p,[]
    if p in (0,2):
        pending=p==2
        while i<len(w) and w[i] in 'UV':
            if w[i]=='U':out.append('U' if pending else 'V')
            elif pending:out.append('UV');pending=False
            else:pending=True
            i+=1
        q=2 if pending else 0
        out=''.join(out)
    else:
        while i<len(w) and w[i] in 'UV':i+=1
        out='V'*i
    x,r=(w[i],w[i+1:]) if i<len(w) else ('Z','')
    if q==0:
        if x=='Z':z='V'
        elif x=='B':z=pref('V',ev(1,r))
        elif x=='C':z='U'+r
        else: assert x=='b';z='C'+r
    elif q==2:
        if x=='Z':z='UB'
        elif x=='B':z=pref('UB',ev(0,r))
        elif x=='b':z=pref('Ub',ev(0,r))
        else:
            assert x=='C'
            g=ev(0,ev(1,r));z=None if g is None else add4(g)
    elif q==1:
        if x=='Z':z='V'
        elif x=='B':z='VC'+r
        elif x=='C':z=ev(3,r)
        else:assert x=='b';z=ev(2,r)
    else:
        if x=='Z':z='VVC'
        elif x=='B':z=pref('V',ev(1,ev(2,r)))
        elif x=='b':z=pref('V',ev(1,ev(1,r)))
        else:assert x=='C';z=None
    return pref(out,z)


def mul_z(x,e):
    """Multiply X-adic coefficient bits by (1+X)^e in F2[X]."""
    while e:
        bit=e&-e
        x ^= x<<bit
        e-=bit
    return x


def basis(x):
    """P(z) -> P(1+X), or inverse, via in-place subset XOR butterfly."""
    # Each coefficient j contributes to all submasks of j. Implement the
    # superset zeta transform on the bit vector using periodic masks.
    n=1<<(max(x.bit_length(),1)-1).bit_length()
    k=1
    while k<n:
        # mask selects positions with bit k=0
        pattern=(1<<k)-1
        mask=((1<<n)-1)//((1<<(2*k))-1)*pattern
        x ^= (x>>k)&mask
        k <<= 1
    return x


@lru_cache(maxsize=100000)
def rule(s,p):
    w=ev(2 if p else 0,s)
    if w is None:return None
    t=w.lstrip('UV');v=w[:len(w)-len(t)]
    m=len(v)
    V=int(v.replace('U','0').replace('V','1'),2) if v else 0
    return t,m+1-p,basis(V),m,V


def one_x(P,s):
    p=1-(P&1)
    q=rule(s,p)
    if q is None:return None
    t,e,C,m,_=q
    N=P if p else ((P^(P<<1))^1)
    assert N&1==0
    return mul_z(N>>1,m)^C,t,e


def div_x_z(x):
    assert x.bit_count()%2==0
    y,j=x>>1,1
    while j<x.bit_length():y^=y>>j;j*=2
    return y


def one_z(P,s):
    p=1-P.bit_count()%2
    q=rule(s,p)
    if q is None:return None
    t,e,_,m,V=q
    return (div_x_z(P if p else (P<<1)^1)<<m)^V,t,e


def direct(P,s,n,*,xadic=True):
    E=0
    for i in range(n):
        a=(one_x if xadic else one_z)(P,s)
        if a is None:return P,s,E,i
        P,s,e=a;E+=e
    return P,s,E,n


@lru_cache(maxsize=200000)
def leaf_low(P,s,n):
    return direct(P,s,n)


def leaf(P,s,n):
    mask=(1<<n)-1
    low,high=P&mask,P>>n
    a,t,E,j=leaf_low(low,s,n)
    return a^(mul_z(high,E)<<(n-j)),t,E,j


def batch(P,s,n):
    """Return (code, suffix, total exponent, successful returns).

    In X-coordinate, x = low + X^k high. For a successful k-step
    prefix, the result is low_result + (1+X)^E high. On failure,
    after j<k steps the perturbation is X^(k-j)(1+X)^E high.
    Recursively split the requested count, never discard high bits.
    """
    if n<=8:return leaf(P,s,n)
    k=n//2
    low=P&((1<<k)-1);high=P>>k
    a,t,E,j=batch(low,s,k)
    a ^= mul_z(high,E)<<(k-j)
    if j<k:return a,t,E,j
    b,u,F,l=batch(a,t,n-k)
    return b,u,E+F,k+l


def split_dyadic_z(P,k):
    """Exact polynomial division by X^k=1+z^k, k a power of two."""
    assert k>0 and k&(k-1)==0
    high=P>>k
    step=k
    while step<P.bit_length():
        high ^= high>>step
        step*=2
    low=P^high^(high<<k)
    assert low.bit_length()<=k
    return low,high


def batch_z(P,s,n):
    if n<=16:return direct(P,s,n,xadic=False)
    k=1<<((n//2).bit_length()-1)
    low,high=split_dyadic_z(P,k)
    a,t,E,j=batch_z(low,s,k)
    a ^= mul_z(high,k-j)<<E
    if j<k:return a,t,E,j
    b,u,F,l=batch_z(a,t,n-k)
    return b,u,E+F,k+l


def test():
    rng=random.Random(3926)
    for n in range(1,130):
        P=rng.getrandbits(n+1)|(1<<n)
        assert basis(basis(P))==P
    for _ in range(500):
        P=rng.getrandbits(rng.randrange(1,500)) or 1
        s=rng.choice(['','B','C','b','BCC','CCC','BUVC','CBUVB'])
        n=rng.randrange(1,150)
        a,t,E,j=direct(P,s,n,xadic=False)
        b,u,F,k=batch(basis(P),s,n)
        assert (a,t,E,j)==(basis(b),u,F,k),(P,s,n)
        assert batch_z(P,s,n)==(a,t,E,j)
    # Uniform prepared hazard from Agent45; 327 successes, fatal at 328.
    P=int('e119800780000000e11980078000000000000000000000000000000000000000e119800780000000e1',16)
    assert batch(basis(P),'',328)[3]==327
    assert batch(basis(P)^((1<<500)|(1<<328)),'',328)[3]==327
    print('tests: 500 independent z-adic comparisons; known 328-phase cylinder passed',flush=True)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--n',type=int,default=100000);ap.add_argument('--chunk',type=int,default=16384);ap.add_argument('--test',action='store_true');ap.add_argument('--z',action='store_true');ap.add_argument('--checkpoint');ap.add_argument('--resume');a=ap.parse_args()
    if a.test:test()
    P,s,N,E=1,'',0,0
    if a.resume:
        import json
        d=json.load(open(a.resume));P=int(d['poly'],16);assert d['basis']==('z' if a.z else 'X');s=d['suffix'];N=d['returns'];E=d['exponent']
    start=perf_counter()
    while N<a.n:
        n=min(a.chunk,a.n-N)
        P,s,e,j=(batch_z if a.z else batch)(P,s,n);N+=j;E+=e
        print('returns',N,'degree',P.bit_length()-1,'suffix_len',len(s),'anomaly',''.join(c for c in s if c not in 'UV')[:120],'exponent',E,'low256',hex(P&((1<<256)-1)),'sec',round(perf_counter()-start,3),flush=True)
        if a.checkpoint:
            import json,os
            tmp=a.checkpoint+'.tmp'
            with open(tmp,'w') as f:json.dump({'returns':N,'exponent':E,'poly':hex(P),'basis':'z' if a.z else 'X','suffix':s},f)
            os.replace(tmp,a.checkpoint)
        if j<n:print('HALT at return',N+1,flush=True);break
    print('final SHA256',hashlib.sha256(P.to_bytes((P.bit_length()+7)//8,'little')+b'|'+s.encode()).hexdigest(),flush=True)

if __name__=='__main__':main()
