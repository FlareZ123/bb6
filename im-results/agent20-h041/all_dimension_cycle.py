
"""Symbolic separated-suffix proof for H041 (paper-level word model).
All branch decisions are coefficientwise; an opaque layer may only be
observed through its proved prefix profile and separated-lift equations.
"""
import sys
from dataclasses import dataclass
from functools import lru_cache
sys.setrecursionlimit(10000)

class Indeterminate(Exception): pass
class S:
    def __init__(self,a=0):
        if isinstance(a,S):self.d=a.d
        elif isinstance(a,int):self.d=() if a==0 else ((-1,a),)
        else:self.d=tuple(sorted((k,v) for k,v in a.items() if v))
    @classmethod
    def var(cls,i):return cls({i:1})
    def __repr__(self):
        return "S("+",".join(f"{k}:{v}" for k,v in self.d)+")"
    def __hash__(self):return hash(dict(self.d).get(-1,0)) if all(k==-1 for k,v in self.d) else hash(self.d)
    def __add__(self,o):
        z=dict(self.d)
        for k,v in S(o).d:z[k]=z.get(k,0)+v
        return S(z)
    __radd__=__add__
    def __neg__(self):return S({k:-v for k,v in self.d})
    def __sub__(self,o):return self+-S(o)
    def __rsub__(self,o):return S(o)+-self
    def __mul__(self,o):
        if not isinstance(o,int):o=o.__index__()
        return S({k:v*o for k,v in self.d})
    __rmul__=__mul__
    def __floordiv__(self,b):
        if not isinstance(b,int):b=b.__index__()
        assert b>0
        if any(k!=-1 and v%b for k,v in self.d):raise Indeterminate("floor",self,b)
        return S({k:v//b for k,v in self.d})
    def __mod__(self,b):return self-(self//b)*b
    def __index__(self):
        if any(k!=-1 for k,v in self.d):raise Indeterminate("index",self)
        return dict(self.d).get(-1,0)
    def __eq__(self,o):
        if not isinstance(o,(S,int)):return False
        a=self-S(o)
        if not a.d:return True
        c=dict(a.d).get(-1,0)
        if (c>0 and all(v>=0 for k,v in a.d)) or (c<0 and all(v<=0 for k,v in a.d)):return False
        raise Indeterminate("eq",self,o)
    def __lt__(self,o):
        a=self-S(o);c=dict(a.d).get(-1,0)
        if c<0 and all(v<=0 for k,v in a.d):return True
        if c>=0 and all(v>=0 for k,v in a.d):return False
        raise Indeterminate("lt",self,o)
    def __le__(self,o):return not S(o)<self
    def __gt__(self,o):return S(o)<self
    def __ge__(self,o):return not self<S(o)
    def __bool__(self):return not self==0


from fractions import Fraction
class Q:
    def __init__(self,a=0):
        if isinstance(a,Q):self.d=a.d
        elif isinstance(a,S):self.d={(() if k==-1 else (f"z{k}",)):Fraction(v) for k,v in a.d}
        elif isinstance(a,(int,Fraction)):self.d={} if a==0 else {():Fraction(a)}
        else:self.d={k:Fraction(v) for k,v in a.items() if v}
    @classmethod
    def var(cls,s):return cls({(s,):1})
    def __add__(self,o):
        z=self.d.copy()
        for k,v in Q(o).d.items():z[k]=z.get(k,0)+v
        return Q(z)
    __radd__=__add__
    def __neg__(self):return Q({k:-v for k,v in self.d.items()})
    def __sub__(self,o):return self+-Q(o)
    def __rsub__(self,o):return Q(o)+-self
    def __mul__(self,o):
        z={}
        for k,v in self.d.items():
            for j,w in Q(o).d.items():
                m=tuple(sorted(k+j));z[m]=z.get(m,0)+v*w
        return Q(z)
    __rmul__=__mul__
    def __truediv__(self,b):return Q({k:v/Fraction(b) for k,v in self.d.items()})
    def __eq__(self,o):return self.d==Q(o).d
    def __repr__(self):return "Q("+str(self.d)+")"
def cum(t,k):
    """Cumulative scans and digit sums from the original Tail(i,0).
    Expand the first separated layer symbolically; lower partial sums are
    opaque polynomial indeterminates. All must telescope at the final join.
    """
    assert 0<=k<=t.c()
    if k==0:return Q(),Q()
    if t.i:
        key=repr(S(k))
        return Q.var(f"L{t.i}:{key}"),Q.var(f"S{t.i}:{key}")
    q,d=k//4,(k%4).__index__() if isinstance(k,S) else k%4
    L,Z=cum(Tail(1,0),q)
    L+=7*Q(q)*(q-1)/2+Q(q)*(BG[0]+7)
    Z+=Q(4*q)
    if d>=1:L+=2*q+1
    if d>=2:L+=2*q+2;Z+=2
    if d>=3:L+=2*q+2
    return L,Z

@dataclass(frozen=True)
class Tail:
    i:int
    k:object
    def H(self):return H//(4**self.i)
    def c(self):return 2*self.H()-1
    def p(self,k):return (k+1)//2
    def complete(self):return self.k==self.c()

@dataclass(frozen=True)
class Join:
    d:int
    tail:Tail

# H, BOUNDS and BG are assigned by the proof driver. BG[i] is the current
# gap in the separated tail layer i. Its child has H/4^(i+1).
H=0
BG=[]
DEPTH=0
exposures=set()
oracle_calls=set()

class Builder:
    def __init__(self):self.r=[];self.pending=None;self.tail=None
    def emit(self,a,b,n=1):
        if not n:return
        assert n>0
        if self.r and self.r[-1][:2]==(a,b):
            self.r[-1]=(a,b,self.r[-1][2]+n)
        else:self.r.append((a,b,n))
    def single(self,a):
        assert self.tail is None
        if self.pending is None:self.pending=a
        else:self.emit(self.pending,a);self.pending=None
    def pairs(self,a,b,n=1):
        if not n:return
        assert self.tail is None
        if self.pending is None:self.emit(a,b,n)
        else:self.emit(self.pending,a);self.emit(b,a,n-1);self.pending=b
    def extend(self,w):
        rs,t=w
        for a,b,n in rs:self.pairs(a,b,n)
        if isinstance(t,Tail):self.addtail(t)
        elif isinstance(t,Join):
            self.single(t.d);self.addtail(t.tail)
        elif t is not None:self.single(t)
    def addtail(self,t):
        assert self.tail is None
        self.tail=t
    def finish(self):
        if self.tail is None:return tuple(self.r),self.pending
        return tuple(self.r),self.tail if self.pending is None else Join(self.pending,self.tail)

def cat(*args):
    b=Builder()
    for x in args:
        if x is None:continue
        if isinstance(x,int):b.single(x)
        else:b.extend(x)
    return b.finish()
def pair(a,b,n=1):return (((a,b,n),) if n else (),None)
def A(w,n):return cat(pair(0,2,n),w) if n else w
def tw(t):return (),t
def P():return (((0,0,1),),2)
def B():return pair(2,2)
def empty():return (),None
@lru_cache(maxsize=None)
def parts(t):
    assert isinstance(t,Tail)
    assert 0<=t.k<=t.c()
    if t.i>=DEPTH:raise Indeterminate("opaque tail overexposure",t)
    exposures.add(t.i)
    q,d=t.k//4,int(t.k%4) if isinstance(t.k,int) else (t.k%4).__index__()
    child=Tail(t.i+1,q)
    assert q<=child.c()
    b=BG[t.i]
    assert b>=child.H()+2 # stronger than separated lift threshold
    z=child.p(q);e=b-q+z
    assert e>=3
    if d==0:return cat(P(),pair(0,2,e)),child
    if d==1:return cat(2,pair(0,2,e)),child
    if d==2:return cat(P(),2,pair(0,2,e-1)),child
    return cat(B(),pair(0,2,e-1)),child
@lru_cache(maxsize=None)
def expose(t):
    p,child=parts(t)
    return cat(p,tw(child))
def unpack_end(t):
    if isinstance(t,Tail):return expose(t)
    if isinstance(t,Join):return cat(t.d,expose(t.tail))
    raise ValueError(t)
def head(w):
    rs,t=w
    if rs:return rs[0][0]
    if isinstance(t,Join):return t.d
    if isinstance(t,Tail):return head(expose(t))
    return t
def drop(w,k):
    rs,t=w
    if not k:return w
    i=0
    while i<len(rs):
        a,b,n=rs[i]
        if k>=2*n:k-=2*n;i+=1
        else:
            n-=k//2;k%=2
            if not k:return (((a,b,n),)+rs[i+1:],t)
            return cat(b,((((a,b,n-1),) if n>1 else ())+rs[i+1:],t))
    if not k:return (),t
    if isinstance(t,Join):return drop(tw(t.tail),k-1)
    if isinstance(t,Tail):return drop(expose(t),k)
    if k==1 and t is not None:return (),None
    raise ValueError("drop beyond length")
def pa(w):
    rs,t=w
    if rs:
        if rs[0][:2]!=(0,2):return 0
        if len(rs)>1:return rs[0][2]
        return rs[0][2]+pa(((),t))
    if isinstance(t,Join) and t.d==0 and head(tw(t.tail))==2:return pa(unpack_end(t))
    return 0
def signedA(w,n):
    if n>=0:return A(w,n)
    assert pa(w)>=-n
    return drop(w,-2*n)
def profile(w):
    a=b=0
    for d,e,n in w[0]:
        if (d,e)==(0,2):a+=n
        elif (d,e)==(0,0):b+=n
        else:return a,b,pa(w)
    t=w[1]
    if isinstance(t,Tail) and not t.complete() and t.k%2==0:b+=1
    if isinstance(t,Join) and t.d==0:
        u,v,_=profile(unpack_end(t))
        a+=u;b+=v
    return a,b,pa(w)
def deficit(w,k):
    a,b,p0=profile(w)
    return -p0 if k<=b else max(-p0,(k-b+1)//2-a)
def crossing(w,a):
    x,c,_=profile(w)
    assert a>0
    return c+2*(a+x)-1
def rem(n,k):return None if n is None else n-k
def lim(n,k):return k if n is None else min(n,k)
def sym(n):return isinstance(n,S) and any(k!=-1 for k,v in n.d)


@lru_cache(maxsize=None)
def F(w,n):
    if n==0:return w,0,Q(),Q()
    if sym(n):
        z=F(w,None)
        if z[1]<=n:return z
    rs,t=w
    if not rs:
        if isinstance(t,Join):return F(unpack_end(t),n)
        if not isinstance(t,Tail):return w,0,Q(),Q()
        oracle_calls.add(t.i)
        k=lim(n,t.c()-t.k)
        assert k>=0
        L0,S0=cum(t,t.k)
        L1,S1=cum(t,t.k+k)
        return A(tw(Tail(t.i,t.k+k)),t.p(t.k+k)-t.p(t.k)),k,L1-L0-Q(t.p(t.k))*k,S1-S0
    if rs[0][1] not in (0,2):return w,0,Q(),Q()
    a,b,c=rs[0]
    if (a,b)==(0,2):
        v,k,L,Z=F((rs[1:],t),n);return A(v,c),k,L+Q(c)*k,Z
    if (a,b)==(0,0):
        k=lim(n,c);L=Q(k)*(k+1)/2
        if k<c:return A((((0,0,c-k),)+rs[1:],t),k),k,L,Q()
        v,h,L2,Z=F((rs[1:],t),rem(n,k));return A(v,c),k+h,L+L2+Q(c)*h,Z
    assert a==2
    return G(drop(w,1),n)

@lru_cache(maxsize=None)
def G(u,n):
    if n==0:return cat(2,u),0,Q(),Q()
    if sym(n):
        z=G(u,None)
        if z[1]<=n:return z
    rs,t=u
    if not rs and isinstance(t,(Tail,Join)):
        return G(unpack_end(t),n)
    h=head(u)
    if h is None or h not in (0,2):return cat(2,u),0,Q(),Q()
    if len(rs)>=2 and rs[0][:2]==(2,2) and rs[1][:2]==(0,2):
        b=rs[0][2];a=rs[1][2]
        if b>=2:
            base=2+(b-2)%3;m=(b-base)//3
            k0,p0,L0,S0,q0={2:(10,5,33,14,1),3:(24,12,164,34,2),4:(20,10,118,30,1)}[base]
            k=k0+24*m;p=p0+12*m
            if a>=q0 and (n is None or n>=k):
                tail=A((rs[2:],t),a-q0)
                v=cat(pair(2,2,2),tail) if base!=4 else cat(B(),pair(0,2),B(),tail)
                w,h,L,Z=F(v,rem(n,k))
                return A(w,p),k+h,L+L0+Q(m)*(166+12*k0)+144*Q(m)*(m-1)+Q(p)*h,Z+S0+36*m
    if len(rs)>=2 and rs[0]==(2,2,1) and rs[1][:2]==(0,2) and (n is None or n>=6):
        a=rs[1][2];k=a if n is None else min(a,n//6)
        v=cat(B(),A((rs[2:],t),a-k))
        q,h,L,Z=G(v,rem(n,6*k))
        return A(q,3*k),6*k+h,L+13*k+9*Q(k)*(k-1)+3*Q(k)*h,Z+8*k
    if rs and rs[0][:2]==(0,2) and (n is None or n>=4):
        a=rs[0][2];T=(rs[1:],t)
        if sym(n):
            z=F(T,None)
            if 4*z[1]+2<=n:want=None;v,k,L,Z=z
            else:want=n//4;v,k,L,Z=F(T,want)
        else:
            want=None if n is None else n//4;v,k,L,Z=F(T,want)
        D=deficit(T,k)
        if D>=a:
            hi=crossing(T,a)
            assert hi<=k
            v,k,L,Z=F(T,hi)
            assert k==hi and deficit(T,k)>=a
            D=deficit(T,k)
        count=4*k;pref=2*k
        L+=7*Q(k)*(k-1)/2+Q(k)*(a+5);Z+=4*k
        uu=signedA(v,a-k)
        if k==0 or (D<a and (want is None or k<want)):
            assert pa(uu)>0
            return A(cat(2,drop(uu,1)),pref+1),count+2,L+2*(pref+1),Z+2
        out,h,L2,Z2=G(uu,rem(n,count));return A(out,pref),count+h,L+L2+Q(pref)*h,Z+Z2
    if rs and rs[0][:2]==(0,0) and (n is None or n>=2):
        a=rs[0][2];k=2*a if n is None else min(2*a,n//2)
        out,h,L,Z=G(drop(u,k),rem(n,2*k));return A(out,k),2*k+h,L+Q(k)*(k+1)+Q(k)*h,Z+2*k
    v=drop(u,1);L0=Z0=Q()
    if h==2:
        v,k,L0,Z0=F(v,1)
        if not k:return cat(2,u),0,Q(),Q()
    if n==1:return cat(pair(0,0),2,v),1,1+L0,2+Z0
    out,k,L,Z=G(v,rem(n,2));return A(out,1),2+k,2+L0+L+k,2+Z0+Z

def rawtail(xs):
    w=tw(Tail(0,0))
    for x in reversed(xs):w=cat(P(),A(w,x))
    return w
def extract(w):
    rs,t=w
    if not isinstance(t,Tail):raise Indeterminate("lost tail",w)
    assert t.complete()
    # all explicit output must be B/A blocks, with the exposed tail layers
    # at the right boundary. The last gap before opaque tail is complete.
    assert len(rs)%2==0
    assert all(rs[i]==(2,2,1) and rs[i+1][:2]==(0,2) for i in range(0,len(rs),2)),rs
    a=[rs[i+1][2] for i in range(0,len(rs),2)]
    assert len(a)>t.i
    for i,x in enumerate(a[len(a)-t.i:] if t.i else []):
        assert x==BG[i]-H//4**(i+1),(i,x)
    return a[:len(a)-t.i],t.i
def clear():
    for f in (F,G,expose,parts):f.cache_clear()
    exposures.clear();oracle_calls.clear()
def step(xs,old_gaps):
    global BG
    BG=old_gaps
    clear()
    u=rawtail(xs[1:])
    v,c0,L0,Z0=F(u,1);assert c0==1 and L0==1 and Z0==0
    z,c,L,Z=F(cat(2,A(v,xs[0])),None)
    output=cat(B(),z)
    out,dep=extract(output)
    Lt,St=cum(Tail(0,0),Tail(0,0).c())
    # F(U,1) was the second special root step. Its one scanned
    # pair is already included in the 90+18*a0 special-root cost.
    LH=L-Lt;SH=Z-St
    assert all(not any(s.startswith(("L","S")) for s in m) for q in (LH,SH) for m in q.d), (LH,SH)
    return out,4+c,dep,max(exposures,default=-1),max(oracle_calls,default=-1),LH,SH
def run(depth=1,power=7,verbose=True):
    global H,DEPTH
    DEPTH=depth
    # H=4^(r-1); every r>=power+1 satisfies this divisibility and bound.
    H=4**power*(1+3*S.var(0))
    x=10**6*H+S.var(1)
    old=[32*(H//4**(i+1))+100+S.var(i+2) for i in range(depth)]
    xs=[x];ret=0;clock=Q()
    r=Q.var("r");asum=Q.var("asum");wsum=Q.var("wsum")
    dsum=Q(H-1)/3;d2sum=(Q(H)*H-1)/15
    for e in range(15):
        a0=xs[0];m=len(xs)
        term=27+28*(Q(sum(xs))+asum-e*dsum+m+r-1)+10*(m+r-1)
        initial=90+18*a0
        Lt=1+14*d2sum+5*dsum-(r-1)+2*(wsum-e*d2sum)-(asum-e*dsum)
        St=8*dsum-2*(r-1)
        xs,k,dep,mx,mc,LH,SH=step(xs,[a-e*(H//4**(i+1)) for i,a in enumerate(old)])
        ret+=k
        clock+=term+initial+24*(k-4)+18*(Lt+LH)+5*(St+SH)
        if verbose:print(e+1,xs,k,"exposed output depth",dep,"max expose",mx,"oracle depth",mc,flush=True)
    assert xs==[3*x+24535*H+3451156],xs
    assert ret==6*x+73590*H+10353468,ret
    expect=162*Q(x)*x+(2650284*Q(H)+372725380)*x+540*wsum+150*asum+12046150044*Q(H)*H+3081104985506*Q(H)+311344384241527+150*r
    assert clock==expect,(clock-expect)
    return xs,ret,clock
if __name__=="__main__":
    run()
    print("All-r cycle, return count and primitive clock certified for r>=8.")
