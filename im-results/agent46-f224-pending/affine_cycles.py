"""Exact F224 run-map compression and guarded affine cycle certificates.
Uses the source-accepted run map and clock, not a new Lean formalization."""
from collections import deque, defaultdict
from dataclasses import dataclass
from itertools import product
import argparse

def alt(a,g):
    return tuple(g^((a-i-1)&1) for i in range(a))

def run_ref(xs):
    k=0; out=[]
    while 2*k+1<len(xs) and xs[2*k+1]==1:
        out.extend(alt(xs[2*k],0)+(1,1,1)); k+=1
    a,b,c,d=(xs[2*k:]+(0,0,0,0))[:4]
    if b>=2:
        out.extend(alt(a,0)+(1,1,1,0)+(1,)*(b-2)+(0,)); cons=2
    elif c:
        out.extend(alt(a,1)+(0,1,0,1)+(1,)*(c-1)+(0,)); cons=3
    elif d:return None
    else:
        out.extend(alt(a,1)+(0,1,1,1,0)); cons=4
    p=0; rr=[]
    for b in out:
        if b:p+=1
        else:rr.append(p); p=0
    assert p==0
    return tuple(rr)+xs[2*k+cons:]

def push_tile(out,t,n):
    if not n:return
    assert t in (-3,-4) and n>0
    if out and out[-1][0]==t:out[-1]=(t,out[-1][1]+n)
    else:out.append((t,n))

def push_lit(out,a):
    if a==1 and out and out[-1][0] in (3,4):
        t,_=out.pop(); push_tile(out,-t,1)
    else:out.append((a,1))

def pack(xs):
    out=[]
    for a in xs:push_lit(out,a)
    return tuple(out)

def unpack(xs):
    return tuple(a for t,n in xs for a in ((-t,1)*n if t<0 else (t,)))

@dataclass(frozen=True)
class Aff:
    a:int
    b:int=0
    def __add__(self,o):
        if not isinstance(o,Aff):o=Aff(o)
        return Aff(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __sub__(self,o):
        if not isinstance(o,Aff):o=Aff(o)
        return Aff(self.a-o.a,self.b-o.b)
    def __mul__(self,o):return Aff(self.a*o,self.b*o)
    __rmul__=__mul__
    def at(self,k):return self.a+self.b*k

class Domain:
    def __init__(self):self.hi=None
    def cap(self,h):self.hi=h if self.hi is None else min(h,self.hi)
    def pos(self,x):
        assert x.a>=0
        if not x.a:
            if x.b:self.cap(0)
            return False
        if x.b<0:self.cap((x.a-1)//-x.b)
        return True

class Concrete:
    @staticmethod
    def pos(x):
        assert x>=0
        return x>0

def scan(xs,dom=Concrete(),num=int,p=0):
    q=deque(xs);out=[];cost=num(0)
    def tile(t,n):
        if not dom.pos(n):return
        if out and out[-1][0]==t:out[-1]=(t,out[-1][1]+n)
        else:out.append((t,n))
    def lit(a):
        if a==1 and out and out[-1][0] in (3,4):
            t,_=out.pop();tile(-t,num(1))
        else:out.append((a,num(1)))
    def pop():
        if not q:return 0
        t,n=q.popleft()
        if t>=0:return t
        if dom.pos(n-1):q.appendleft((t,n-1))
        q.appendleft((1,num(1)))
        return -t
    def peek2():
        if not q:return 0,0
        t,n=q[0]
        if t<0:return -t,1
        if len(q)==1:return t,0
        return t,abs(q[1][0])
    def emit(w):
        nonlocal p
        for b in w:
            if b:p+=1
            else:lit(p);p=0
    while q:
        t,n=q[0]
        if t<0:
            q.popleft()
            lit(p+int(t==-4));lit(1)
            tile(t,n-1);p=3;cost+=16*n
        else:
            a,b=peek2()
            if b!=1:break
            assert pop()==a and pop()==1
            emit(alt(a,0)+(1,1,1));cost+=2*a+8+2*(a%2)
    a=pop();b=pop()
    if b>=2:
        emit(alt(a,0)+(1,1,1,0)+(1,)*(b-2)+(0,));mode=0;t0=8
    else:
        c=pop()
        if c:
            emit(alt(a,1)+(0,1,0,1)+(1,)*(c-1)+(0,));mode=1;t0=6
        else:
            d=pop()
            if d:return None
            emit(alt(a,1)+(0,1,1,1,0));mode=1;t0=8
    assert p==0
    cost+=2*a+t0+3+2*(mode^(a&1))
    for t,n in q:
        if t<0:tile(t,n)
        else:lit(t)
    return tuple(out),cost

def skel(s):return tuple(t for t,n in s)
def check_cycle(x,y,period):
    assert skel(x)==skel(y)
    dom=Domain()
    z=tuple((t,Aff(n,m-n)) for (t,n),(_,m) in zip(x,y))
    for t,n in z:assert dom.pos(n)
    initial=z;cost=Aff(0)
    for _ in range(period):
        v=scan(z,dom,Aff)
        if v is None or dom.hi==0:return None
        z,c=v;cost+=c
    expect=tuple((t,Aff(n.a+n.b,n.b)) for t,n in initial)
    if z!=expect:return None
    return dom.hi,cost,initial

def run(limit=10**12,maxcalls=100000,maxperiod=128):
    s=pack((3,));i=0;clock=9;seen={};calls=0;skips=0;periods=defaultdict(int)
    while i<limit and calls<maxcalls:
        key=skel(s)
        if key in seen:
            j,x=seen[key];P=i-j
            if P<=maxperiod:
                r=check_cycle(x,s,P)
                if r:
                    K,c,init=r
                    if K is None:
                        return dict(unbounded=True,root=i,period=P,state=s,base=x,clock=c)
                    N=min(K,(limit-i)//P)
                    if N>=2:
                        s=tuple((t,n.at(N+1)) for t,n in init)
                        i+=N*P;clock+=N*c.a+c.b*N*(N+1)//2
                        calls+=P;skips+=N*P;periods[P]+=N
                        seen.clear();continue
        seen[key]=(i,s)
        if len(seen)>512:seen.clear()
        q=scan(s)
        if q is None:return dict(halt=True,root=i,clock_before_macro=clock,state=s)
        s,c=q;i+=1;clock+=c;calls+=1
    return dict(root=i,clock=clock,calls=calls,skips=skips,periods=dict(periods),chunks=len(s))

def tests():
    n=0
    for size in range(7):
        for xs in product(range(5),repeat=size):
            q=scan(pack(xs));r=run_ref(xs)
            assert (None if q is None else unpack(q[0]))==r
            t=scan(pack(xs),p=3)
            assert (None if t is None else unpack(t[0]))==(None if r is None else (r[0]+3,)+r[1:])
            if q is not None:assert q[1]==t[1]
            n+=1
    m=0
    for xs in product(range(5),repeat=5):
        d=Domain();z=tuple((t,Aff(n,2 if t<0 else 0)) for t,n in pack(xs))
        out=scan(z,d,Aff)
        for k in range(min(d.hi if d.hi is not None else 3,3)+1):
            cx=tuple((t,n.at(k)) for t,n in z);v=scan(cx)
            if out is None:assert v is None
            else:
                zz,cc=out
                assert v==(tuple((t,n.at(k)) for t,n in zz),cc.at(k))
        m+=1
    print(dict(literal_tests=n,affine_tests=m))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--tests",action="store_true");p.add_argument("--calls",type=int,default=100000)
    a=p.parse_args()
    if a.tests:tests()
    else:print(run(maxcalls=a.calls))
