"""Exact cubic reciprocity filter for D_m=2**m+3, m even >=2."""
from math import gcd

def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c-b*d

def conj(z):
    a,b=z;return a-b,-b

def norm(z):
    a,b=z;return a*a-a*b+b*b

def nearest(a,n):
    return (2*a+n)//(2*n)

def rem(z,w):
    n=norm(w);a,b=mul(z,conj(w)); c,d=mul((nearest(a,n),nearest(b,n)),w)
    return z[0]-c,z[1]-d

def cubic(a,b):
    """Exponent in {0,1,2}; None if non-coprime. b primary, not zero."""
    assert b[0]%3==1 and b[1]%3==0
    e=0
    while norm(b)>1:
        a=rem(a,b)
        if a==(0,0): return None
        while (a[0]+a[1])%3==0:
            x,y=a;a=((2*x-y)//3,(x+y)//3)
            e+=(b[0]-1)//3
        k=0
        while a[1]%3:
            a=mul(a,(0,1));k+=1
            assert k<=2
        if a[0]%3==2:a=(-a[0],-a[1])
        assert a[0]%3==1 and a[1]%3==0
        e-=k*((norm(b)-1)//3)
        a,b=b,a
    return e%3

def symbol(m,u):
    """chi_alpha(u), alpha=2**(m//2)+1+2*omega, norm 2**m+3."""
    assert m>=2 and m%2==0
    if not u:return None
    u=abs(u); j=0
    while u%3==0: u//=3;j+=1
    x9=pow(2,m//2,9)
    if m%4==0:
        A,B=-2,x9-1
    else:
        A,B=x9-1,x9+1
    # 3=-omega**2*(1-omega)**2
    e3=2*((norm((A,B))-1)//3+(A-1)//3)
    if u==1:return (j*e3)%3
    x=pow(2,m//2,u)
    a=(-2,x-1) if m%4==0 else (x-1,x+1)
    e=cubic(a,(u if u%3==1 else -u,0))
    return None if e is None else (e+j*e3)%3

def maybe(m,n,C):
    if m%2: return True
    e=symbol(m,-C)
    return e is not None and e==n*(1 if m%4==0 else 2)%3

if __name__=='__main__':
    from sympy import factorint
    from random import Random
    r=Random(1701); tests=0
    for m in range(2,81,2):
        D=2**m+3; x=2**(m//2); fs=factorint(D)
        for p in fs: assert p%3==1
        for u in list(range(-100,101))+[r.randrange(-10**12,10**12) for _ in range(100)]:
            v=0
            if gcd(D,u)!=1: v=None
            else:
                for p,k in fs.items():
                    root=(-(x+1)*pow(2,-1,p))%p
                    t=pow(u,(p-1)//3,p)
                    v+=k*[1,root,root*root%p].index(t)
                v%=3
            a=symbol(m,u)
            assert a==v,(m,u,a,v)
            tests+=1
    print('independent prime-factor comparisons:',tests)
    for m in range(2,80,2):
        D=2**m+3
        for n in range(100):
            assert maybe(m,n,-pow(2,n,D))
    print('true divisibility tests:',39*100)
