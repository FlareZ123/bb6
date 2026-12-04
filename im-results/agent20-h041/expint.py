"""Exact sparse base-3 exponential polynomials with nested exponents.
Public values are integers; coefficients are rational. No approximate branches.
Unsupported factoring/materialization raises, never guesses.
"""
import math,sys
from fractions import Fraction
from functools import cmp_to_key,lru_cache
SHIFT_LIMIT=128

def ecmp(a,b):
    if isinstance(a,int) and isinstance(b,int):return (a>b)-(a<b)
    if a is b:return 0
    return esign(esub(a,b))
def esign(a):
    if isinstance(a,int):return (a>0)-(a<0)
    assert a.terms
    E,c=a.terms[0]
    if len(a.terms)==1:return 1 if c>0 else -1
    total=sum(abs(v) for e,v in a.terms[1:])
    ratio=total/abs(c)
    k=max(1,ratio.numerator.bit_length()-ratio.denominator.bit_length()+2)
    delta=esub(E,a.terms[1][0])
    if ecmp(delta,k)>=0:return 1 if c>0 else -1
    vals=[(E,c)];j=1
    while j<len(a.terms):
        e,v=a.terms[j];d=esub(E,e)
        if ecmp(d,k)>0:break
        vals.append((e,v));j+=1
    if len(vals)==1:raise ArithmeticError("dominance failed")
    e0=vals[-1][0]
    c0=sum(v*3**eint(esub(e,e0)) for e,v in vals)
    return esign(enorm([(e0,c0)]+list(a.terms[j:])))

def eint(a):
    if isinstance(a,int):return a
    z=Fraction(0)
    for e,c in a.terms:
        if ecmp(e,100000)>0:raise OverflowError("refusing to expand symbolic integer")
        z+=c*3**eint(e)
    assert z.denominator==1,z
    return z.numerator

def eparts(a):
    if isinstance(a,ENum):return a.terms
    if isinstance(a,(int,Fraction)):return ((0,Fraction(a)),) if a else ()
    raise TypeError(type(a))

def enorm(terms):
    terms=[(e,Fraction(c)) for e,c in terms if c]
    if not terms:return 0
    out=[]
    for e,c in terms:
        if ecmp(e,0)<0:raise ValueError("negative exponent")
        if isinstance(e,int) and e<=SHIFT_LIMIT:
            c*=3**e;e=0
        out.append((e,c))
    out.sort(key=cmp_to_key(lambda a,b:ecmp(b[0],a[0])))
    merged=[]
    for e,c in out:
        if merged:
            E,C=merged[-1];d=esub(E,e)
            if ecmp(d,SHIFT_LIMIT)<=0:
                v=C*3**eint(d)+c
                merged.pop()
                if v:merged.append((e,v))
                continue
        merged.append((e,c))
    if not merged:return 0
    if len(merged)==1 and ecmp(merged[0][0],0)==0:
        c=merged[0][1]
        if c.denominator==1:return c.numerator
    o=object.__new__(ENum);o.terms=tuple(merged);o._hash=None
    return o

def eadd(a,b):
    if isinstance(a,int) and isinstance(b,int):return a+b
    if isinstance(a,int) and not a:return b
    if isinstance(b,int) and not b:return a
    return enorm(eparts(a)+eparts(b))
def eneg(a):
    if isinstance(a,int):return -a
    return enorm((e,-c) for e,c in a.terms)
def esub(a,b):return eadd(a,eneg(b))
def emul(a,b):
    if isinstance(a,int) and isinstance(b,int):return a*b
    return enorm((eadd(e,f),c*d) for e,c in eparts(a) for f,d in eparts(b))
def escale(a,b):
    if isinstance(a,int):
        c=a*b
        if isinstance(c,int):return c
        if c.denominator==1:return c.numerator
        return enorm([(0,c)])
    return enorm((e,c*b) for e,c in a.terms)

@lru_cache(maxsize=4096)
def phi(m):
    n=m;res=m;d=2
    while d*d<=n:
        # CPython integer-hash modulus is a known Mersenne prime.
        if n==sys.hash_info.modulus:
            res-=res//n;n=1;break
        if n%d==0:
            res-=res//d
            while n%d==0:n//=d
        d=3 if d==2 else d+2
        if d>100000 and d*d<=n:raise ArithmeticError(f"unfactored modulus {m}")
    if n>1:res-=res//n
    return res

def pow3mod(e,m):
    if m==1:return 0
    if isinstance(e,int):return pow(3,e,m)
    a=m;k=0
    while a%3==0:a//=3;k+=1
    if ecmp(e,k)<0:return pow(3,eint(e),m)
    if a==1:return 0
    if k==0:return pow(3,emod(e,phi(a)),a)
    q=3**k;v=pow(3,emod(e,phi(a)),a)
    return q*((v*pow(q,-1,a))%a)

def emod(a,m):
    if isinstance(m,ENum):m=eint(m)
    if isinstance(a,int):return a%m
    if m<=0:raise ValueError("positive modulus only")
    if m==1:return 0
    D=math.lcm(*(c.denominator for e,c in a.terms));q=m*D
    v=sum((int(c*D)%q)*pow3mod(e,q) for e,c in a.terms)%q
    assert v%D==0,("nonintegral expression",a,m)
    return v//D
def ediv(a,b):
    if isinstance(b,ENum):b=eint(b)
    if isinstance(a,int):return a//b
    if b<=0:raise ValueError("positive divisor only")
    return escale(esub(a,emod(a,b)),Fraction(1,b))
def epow3(e):
    assert ecmp(e,0)>=0
    if isinstance(e,int) and e<=10000:return 3**e
    return enorm([(e,1)])

class ENum:
    __slots__=("terms","_hash")
    def __repr__(self):
        def short(x):
            if isinstance(x,int):return str(x) if x.bit_length()<100 else f"<int:{x.bit_length()}b>"
            return repr(x)
        return "E["+",".join(f"{short(c.numerator)}/{c.denominator}*3^({short(e)})" for e,c in self.terms)+"]"
    def __hash__(self):
        if self._hash is None:
            P=sys.hash_info.modulus
            r=emod(self,P);h=r if esign(self)>=0 else -((-r)%P)
            self._hash=-2 if h==-1 else h
        return self._hash
    def __add__(self,b):return eadd(self,b)
    __radd__=__add__
    def __neg__(self):return eneg(self)
    def __sub__(self,b):return esub(self,b)
    def __rsub__(self,b):return esub(b,self)
    def __mul__(self,b):return emul(self,b)
    __rmul__=__mul__
    def __floordiv__(self,b):return ediv(self,b)
    def __mod__(self,b):return emod(self,b)
    def __eq__(self,b):
        if not isinstance(b,(int,ENum)):return False
        return ecmp(self,b)==0
    def __lt__(self,b):return ecmp(self,b)<0
    def __le__(self,b):return ecmp(self,b)<=0
    def __gt__(self,b):return ecmp(self,b)>0
    def __ge__(self,b):return ecmp(self,b)>=0
    def __bool__(self):return esign(self)!=0
    def __index__(self):return eint(self)
    def __int__(self):return eint(self)

def encode(x):
    if isinstance(x,int):return {"i":str(x)}
    return {"e":[[encode(e),str(c.numerator),str(c.denominator)] for e,c in x.terms]}
def decode(x):
    if "i" in x:return int(x["i"])
    return enorm((decode(e),Fraction(int(n),int(d))) for e,n,d in x["e"])

def selftest():
    import random
    rng=random.Random(741)
    for _ in range(250):
        a0=rng.randrange(200,1000);b0=rng.randrange(200,1000)
        x=enorm([(a0,rng.randrange(-1000,1000)),(b0,rng.randrange(-1000,1000)),(0,5)])
        b=rng.randrange(1,100);z=eint(x)
        assert hash(x)==hash(z)
        assert emod(x,b)==z%b
        assert eint(ediv(x,b))==z//b
        assert eint(x*x)==z*z
        assert decode(encode(x))==x
    print("exact arithmetic regression passed")
if __name__=="__main__":selftest()
