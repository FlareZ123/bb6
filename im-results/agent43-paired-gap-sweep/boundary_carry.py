"""Reproduce the exact half-exit calculations and the bounded V test.
Nearest-first words, implicit infinite zeros; counts exclude the absent query.
No assertion here is a proof of all-time closure."""
from functools import lru_cache
from itertools import product

VARIANTS = ('1RA','1LB','1RD')
def table(v):
    codes = ['1RB','0RC','1LC','0LD','1RA','0LB','1LE','0RA',v,'1LF','0LC','---']
    return [None if s=='---' else (ord(s[2])-65,int(s[0]),s[1]=='R') for s in codes]

def enc(s):
    return sum(int(b)<<i for i,b in enumerate(s))

def dec(n):
    return bin(n)[2:][::-1] if n else ''

def exit_fn(t,side):
    busy=set()
    @lru_cache(maxsize=500000)
    def ex(q,x):
        key=q,x
        if key in busy: raise RuntimeError('cyclic exit dependency')
        busy.add(key)
        try:
            a=t[2*q+(x&1)]
            if a is None: return 0,None,x
            p,w,d=a
            if d!=side: return 1,p,(x&~1)|w
            n,p,y=ex(p,x>>1)
            if p is None: return n+1,None,y
            m,p,z=ex(p,(y<<1)|w)
            return n+m+1,p,z
        finally: busy.remove(key)
    return ex

def step(t,c):
    q,l,s,r=c
    a=t[2*q+s]
    if a is None: return None
    q,w,d=a
    return (q,(l<<1)|w,r&1,r>>1) if d else (q,l>>1,l&1,(r<<1)|w)

def sweep(t,el,er,l):
    q,s,r,n=1,0,0,0
    for _ in range(l.bit_length()+1):
        m,q,r=el(q,(r<<1)|s); n+=m
        if q is None: return None,n
        s,l=l&1,l>>1
    for _ in range(r.bit_length()+1):
        m,q,l=er(q,(l<<1)|s); n+=m
        if q is None: return None,n
        s,r=r&1,r>>1
    for _ in range(10):
        if (q,s,r)==(1,0,0): return l,n
        c=step(t,(q,l,s,r))
        if c is None: return None,n
        q,l,s,r=c; n+=1
    raise RuntimeError('normalization did not return')

def U(w):
    return w.startswith('1') and w.endswith('1') and all(s not in w for s in ('00','111','11011'))

def V(w):
    return U(w) or (w.startswith('10010101') and U(w[3:]))

def words(n):
    for k in range(n+1):
        for seq in product(('01','011'),repeat=k):
            for p in ('1','11'):
                w=p+''.join(seq)
                if U(w):
                    yield w
                    if V('100'+w): yield '100'+w

def formula(v,k):
    if v=='1RA':
        return (4*k*k+14*k+5,0,2*k+1) if k%2==0 else (4*k*k+6*k+1,1,2*k)
    if v=='1LB':
        return (4*k*k+22*k+17,0,2*k+3) if k%2==0 else (4*k*k+14*k+5,1,2*k+2)
    return (4*k*k+10*k+5,1,2*k+1) if k%2==0 else (4*k*k+18*k+13,0,2*k+2)

if __name__=='__main__':
    import sys
    sys.setrecursionlimit(50000)
    for v in VARIANTS:
        t=table(v); el=exit_fn(t,True); er=exit_fn(t,False)
        for k in range(50):
            assert er(1,enc('01'*k))==(4*k+3,2,enc('01'*(k+1)))
            assert er(2,enc('1'+'01'*k))==(4*k+5,0,enc('1'+'01'*(k+1)))
            c,q,m=formula(v,k)
            assert er(1,enc('01'*k+'1'))==(c,q,enc('1'+'01'*m))
            assert er(2,enc('1'+'01'*k+'1')) == ((c+2,1,enc('11'+'01'*m)) if q==0 else (c+4*m+8,2,enc('01'*(m+2))))
        checked=0
        for w in words(13):
            z,n=sweep(t,el,er,enc(w))
            assert z is not None and V(dec(z)),(v,w,z,n)
            checked+=1
        print(v, '50 carry lengths;',checked,'V words checked')
