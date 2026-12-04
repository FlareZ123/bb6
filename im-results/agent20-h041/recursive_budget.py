#!/usr/bin/env python3
"""Exact pair-run H041 terminal-event simulation. See RecursiveBudget.md."""
import sys, json, argparse, itertools
sys.setrecursionlimit(10000)

class Builder:
    def __init__(self):
        self.r=[]; self.pending=None
    def emit(self,a,b,n=1):
        if not n:return
        assert n>0
        if self.r and self.r[-1][:2]==(a,b):
            self.r[-1]=(a,b,self.r[-1][2]+n)
        else:self.r.append((a,b,n))
    def single(self,a):
        if self.pending is None:self.pending=a
        else:self.emit(self.pending,a);self.pending=None
    def pairs(self,a,b,n=1):
        if not n:return
        if self.pending is None:self.emit(a,b,n)
        else:self.emit(self.pending,a);self.emit(b,a,n-1);self.pending=b
    def K(self,d,n=1):
        if d==0:self.pairs(0,2,n)
        elif d==2:
            for _ in range(n):self.pairs(0,0);self.single(2)
        elif d==4:
            assert n==1;self.pairs(0,0);self.pairs(0,2)
        else:raise ValueError(d)
    def J(self,d):
        for a in ((4,) if d==0 else (2,)+(0,)*(d//2-1)+(2,)):self.single(a)
    def extend(self,w):
        rs,t=w
        for a,b,n in rs:self.pairs(a,b,n)
        if t is not None:self.single(t)
    def finish(self):return tuple(self.r),self.pending

def cat(*args):
    b=Builder()
    for x in args:
        if x is None:continue
        if isinstance(x,int):b.single(x)
        else:b.extend(x)
    return b.finish()
def pair(a,b,n=1):return (((a,b,n),) if n else (),None)
def A(w,n):return cat(pair(0,2,n),w) if n else w
def head(w):return w[0][0][0] if w[0] else w[1]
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
    if k==1 and t is not None:return (),None
    raise ValueError('drop beyond length')
def rem(n,k):return None if n is None else n-k
def lim(n,k):return k if n is None else min(n,k)

def F(w,n):
    if n==0:return w,0,0,0
    rs,t=w
    if not rs or rs[0][1] not in (0,2):return w,0,0,0
    a,b,c=rs[0]
    if (a,b)==(0,2):
        v,k,L,S=F((rs[1:],t),n);return A(v,c),k,L+c*k,S
    if (a,b)==(0,0):
        k=lim(n,c);L=k*(k+1)//2
        if k<c:return A((((0,0,c-k),)+rs[1:],t),k),k,L,0
        v,h,L2,S2=F((rs[1:],t),rem(n,k))
        return A(v,c),k+h,L+L2+c*h,S2
    assert a==2
    return G(drop(w,1),n)

def G(u,n):
    if n==0:return cat(2,u),0,0,0
    h=head(u)
    if h is None or h not in (0,2):return cat(2,u),0,0,0
    rs,t=u
    if rs and rs[0][:2]==(0,2) and (n is None or n>=4):
        a=rs[0][2];want=a if n is None else min(a,n//4)
        v,k,L,S=F((rs[1:],t),want)
        count=4*k;pref=2*k;L+=7*k*(k-1)//2+(a+5)*k;S+=4*k
        uu=A(v,a-k)
        if k<want:
            out=cat(2,drop(uu,1))
            return A(out,pref+1),count+2,L+2*(pref+1),S+2
        out,h,L2,S2=G(uu,rem(n,count))
        return A(out,pref),count+h,L+L2+pref*h,S+S2
    if rs and rs[0][:2]==(0,0) and (n is None or n>=2):
        a=rs[0][2];k=2*a if n is None else min(2*a,n//2)
        out,h,L,S=G(drop(u,k),rem(n,2*k))
        return A(out,k),2*k+h,k*(k+1)+L+k*h,2*k+S
    v=drop(u,1);L0=S0=0
    if h==2:
        v,k,L0,S0=F(v,1)
        if not k:return cat(2,u),0,0,0
    if n==1:return cat(pair(0,0),2,v),1,1+L0,2+S0
    out,k,L,S=G(v,rem(n,2))
    return A(out,1),2+k,2+L0+L+k,2+S0+S

def first_zero(w):
    rs,t=w;bld=Builder();j=s=0
    i=next((i for i,(a,b,n) in enumerate(rs) if b==0),None)
    if i is None:return None
    for l,(a,b,n) in enumerate(rs[:i+1]):
        k=n if l<i else 1;j+=k;s+=a*k
        if l==0:bld.J(a);k-=1
        if k:bld.K(a,k)
    a,b,n=rs[i]
    if n>1:bld.pairs(a,b,n-1)
    for a,b,n in rs[i+1:]:bld.pairs(a,b,n)
    if t is not None:bld.single(t)
    return bld.finish(),14+18*(j-1)+5*s

def normalize(w):
    count=clock=0
    while True:
        rs,t=w
        if rs and rs[0][:2]==(2,2):
            v,k,L,S=F(drop(w,2),None)
            return cat(pair(2,2),v),count+k,clock+24*k+18*L+5*S
        z=first_zero(w)
        if z is None:return w,count,clock
        w,c=z;count+=1;clock+=c
        assert count<=3

def event(w):
    rs,t=w;bld=Builder()
    if not rs:
        if t in (1,3,5):
            for i in range((t+1)//2):bld.single(0)
            bld.single(3)
        elif t==0:bld.single(5)
        else:
            bld.single(2)
            for i in range(t//2-1):bld.single(0)
            bld.single(3)
        return bld.finish()
    if t is None:
        if rs[-1][1]==1:return None
        for a,b,n in rs:bld.K(a,n)
        bld.single(0 if rs[-1][1]==3 else 1)
    else:
        if t in (1,3):
            for a,b,n in rs:bld.K(a,n)
            for i in range((t+1)//2):bld.single(0)
            bld.single(3)
        else:
            a,b,n=rs[0];bld.J(a)
            if n>1:bld.K(a,n-1)
            for a,b,n in rs[1:]:bld.K(a,n)
            for i in range(1+t//2):bld.single(0)
            bld.single(3)
    return bld.finish()

def event_clock(w):
    rs,t=w;n=sum(c for a,b,c in rs);s=sum(a*c for a,b,c in rs)
    if t is not None:
        j=n;s+=t
        return 12+28*j+5*s if t in (1,3,5) else 14+18*j+5*s
    j=n-1
    return 5+6*j+3*s if rs[-1][1]==1 else 31+28*j+5*s

def kind(w):
    rs,t=w
    return 'odd'+str(t) if t is not None else ('even' if rs[-1][1]==2 else 'stop'+str(rs[-1][1]))
def expand(w):
    rs,t=w
    return tuple(x for a,b,n in rs for _ in range(n) for x in (a,b))+(() if t is None else (t,))
def pack(u):
    b=Builder()
    for x in u:b.single(x)
    return b.finish()
def literal_F(w):
    for i in range(0,len(w)-1,2):
        if w[i+1]==0:
            s=w[:i+2:2]
            return tuple(x for d in s for x in (0,)*(1+d//2)+(2,))+w[i+2:],len(s),sum(s)
        if w[i+1]!=2:break
    return None

def test():
    tests=0
    for m in range(9):
        for bits in itertools.product((0,2),repeat=m):
            for tail in ((),(1,),(3,)):
                u=bits+tail
                for n in (0,1,2,3,4,5,8,13,None):
                    v=u;k=L=S=0
                    while n is None or k<n:
                        z=literal_F(v)
                        if z is None:break
                        v,l,s=z;k+=1;L+=l;S+=s
                    q,h,l,s=F(pack(u),n)
                    assert (expand(q),h,l,s)==(v,k,L,S),(u,n)
                    tests+=1
    print(json.dumps({'literal_F_tests':tests}))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--events',type=int,default=39)
    p.add_argument('--resume')
    p.add_argument('--test',action='store_true')
    a=p.parse_args()
    if a.test:test();return
    w=((),3);clock=8;returns=0;start=0
    if a.resume:
        with open(a.resume) as f:d=json.load(f)
        w=(tuple(tuple(r) for r in d['word'][0]),d['word'][1])
        clock=d['clock'];returns=d['returns'];start=d['event']
    for i in range(start,a.events):
        rs,t=w
        print(json.dumps(dict(event=i,kind=kind(w),length=2*sum(n for _,_,n in rs)+(t is not None),clock=clock,returns=returns,word=w)),flush=True)
        v=event(w);clock+=event_clock(w);returns+=1
        if v is None:
            print(json.dumps({'halt_defined_steps':clock}));break
        w,k,c=normalize(v);returns+=k;clock+=c

if __name__=='__main__':main()
