#!/usr/bin/env python3
"""Signed-prefix deficit evaluator, extending recursive_budget.py."""
from recursive_budget import *
from functools import lru_cache

def pa(w):
    return w[0][0][2] if w[0] and w[0][0][:2]==(0,2) else 0
def signedA(w,n):
    if n>=0:return A(w,n)
    assert pa(w)>=-n
    return drop(w,-2*n)
def prefix_profile(w):
    # Counts of A=02 and C=00 in the maximal zero-first pair prefix.
    a=b=0
    for d,e,n in w[0]:
        if (d,e)==(0,2):a+=n
        elif (d,e)==(0,0):b+=n
        else:break
    return a,b,pa(w)

def profile_deficit(w,k):
    a,b,p0=prefix_profile(w)
    return -p0 if k<=b else max(-p0,(k-b+1)//2-a)

def first_crossing(w,a):
    # First positive deficit crossing if that many F calls exist.
    assert a>0
    A,C,_=prefix_profile(w)
    return C+2*(a+A)-1

@lru_cache(maxsize=200000)
def Fd(w,n):
    if n==0:return w,0,0,0,-pa(w)
    rs,t=w
    if not rs or rs[0][1] not in (0,2):return w,0,0,0,-pa(w)
    a,b,c=rs[0]
    if (a,b)==(0,2):
        v,k,L,S,D=Fd((rs[1:],t),n);return A(v,c),k,L+c*k,S,D-c
    if (a,b)==(0,0):
        k=lim(n,c);L=k*(k+1)//2
        if k<c:return A((((0,0,c-k),)+rs[1:],t),k),k,L,0,0
        v,h,L2,S2,D=Fd((rs[1:],t),rem(n,k))
        return A(v,c),k+h,L+L2+c*h,S2,max(0,D)
    assert a==2
    return Gd(drop(w,1),n)
@lru_cache(maxsize=200000)
def Gd(u,n):
    if n==0:return cat(2,u),0,0,0,0
    h=head(u)
    if h is None or h not in (0,2):return cat(2,u),0,0,0,0
    rs,t=u
    # Exact cluster normalizer, proved by a 24-call periodic prefix identity.
    if len(rs)>=2 and rs[0][:2]==(2,2) and rs[1][:2]==(0,2):
        b=rs[0][2];a=rs[1][2]
        if b>=2:
            base=2+(b-2)%3;m=(b-base)//3
            k0,p0,L0,S0,q0={2:(10,5,33,14,1),3:(24,12,164,34,2),4:(20,10,118,30,1)}[base]
            k=k0+24*m;p=p0+12*m;L=L0+m*(166+12*k0)+144*m*(m-1);S=S0+36*m
            if a>=q0 and (n is None or n>=k):
                tail=A((rs[2:],t),a-q0)
                v=cat(pair(2,2,2),tail) if base!=4 else cat(pair(2,2),pair(0,2),pair(2,2),tail)
                w,h,L2,S2,D=Fd(v,rem(n,k))
                return A(w,p),k+h,L+L2+p*h,S+S2,p+max(0,D)
    # Six-call collision block: 2 B A^a T -> A^3 2 B A^(a-1) T.
    if len(rs)>=2 and rs[0]==(2,2,1) and rs[1][:2]==(0,2) and (n is None or n>=6):
        a=rs[1][2];k=a if n is None else min(a,n//6)
        v=cat(pair(2,2),A((rs[2:],t),a-k))
        q,h,L,S,D=Gd(v,rem(n,6*k))
        return A(q,3*k),6*k+h,13*k+9*k*(k-1)+L+3*k*h,8*k+S,3*k+D
    if rs and rs[0][:2]==(0,2) and (n is None or n>=4):
        a=rs[0][2];T=(rs[1:],t)
        # A nonliteral (symbolic) budget can be sufficient without dividing it.
        if n is not None and not isinstance(n,int):
            z=Fd(T,None)
            if 4*z[1]+2<=n:want=None;v,k,L,S,D=z
            else:want=n//4;v,k,L,S,D=Fd(T,want)
        else:
            want=None if n is None else n//4
            v,k,L,S,D=Fd(T,want)
        if D>=a:
            hi=first_crossing(T,a)
            assert hi<=k
            v,k,L,S,D=Fd(T,hi)
            assert k==hi and D>=a
        count=4*k;pref=2*k
        L+=7*k*(k-1)//2+(a+5)*k;S+=4*k
        uu=signedA(v,a-k)
        if k==0 or (D<a and (want is None or k<want)):
            assert pa(uu)>0
            out=cat(2,drop(uu,1))
            return A(out,pref+1),count+2,L+2*(pref+1),S+2,pref+1
        out,h,L2,S2,D2=Gd(uu,rem(n,count))
        return A(out,pref),count+h,L+L2+pref*h,S+S2,pref+D2
    if rs and rs[0][:2]==(0,0) and (n is None or n>=2):
        a=rs[0][2];k=2*a if n is None else min(2*a,n//2)
        out,h,L,S,D=Gd(drop(u,k),rem(n,2*k))
        return A(out,k),2*k+h,k*(k+1)+L+k*h,2*k+S,k+D
    v=drop(u,1);L0=S0=0
    if h==2:
        v,k,L0,S0,D=Fd(v,1)
        if not k:return cat(2,u),0,0,0,0
    if n==1:return cat(pair(0,0),2,v),1,1+L0,2+S0,1
    out,k,L,S,D=Gd(v,rem(n,2))
    return A(out,1),2+k,2+L0+L+k,2+S0+S,1+D
def normalize_d(w):
    count=clock=0
    while True:
        rs,t=w
        if rs and rs[0][:2]==(2,2):
            v,k,L,S,D=Fd(drop(w,2),None)
            return cat(pair(2,2),v),count+k,clock+24*k+18*L+5*S
        z=first_zero(w)
        if z is None:return w,count,clock
        w,c=z;count+=1;clock+=c
        assert count<=3
def test_d():
    tests=0
    for m in range(9):
        for bits in itertools.product((0,2),repeat=m):
            for tail in ((),(1,),(3,)):
                u=bits+tail
                for n in (0,1,2,3,4,5,8,13,None):
                    v=u;k=L=S=0;D=-pa(pack(u))
                    while n is None or k<n:
                        z=literal_F(v)
                        if z is None:break
                        v,l,s=z;k+=1;L+=l;S+=s;D=max(D,k-pa(pack(v)))
                    q,h,l,s,d=Fd(pack(u),n)
                    assert (expand(q),h,l,s,d)==(v,k,L,S,D),(u,n)
                    tests+=1
    print(json.dumps({'literal_deficit_tests':tests}))
def main_d():
    p=argparse.ArgumentParser()
    p.add_argument('--events',type=int,default=39);p.add_argument('--resume')
    p.add_argument('--test',action='store_true');a=p.parse_args()
    if a.test:test_d();return
    w=((),3);clock=8;returns=0;start=0
    if a.resume:
        with open(a.resume) as f:d=json.load(f)
        w=(tuple(tuple(r) for r in d['word'][0]),d['word'][1])
        clock=d['clock'];returns=d['returns'];start=d['event']
    for i in range(start,a.events):
        rs,t=w
        print(json.dumps(dict(event=i,kind=kind(w),length=2*sum(n for _,_,n in rs)+(t is not None),clock=clock,returns=returns,word=w)),flush=True)
        if i+1==a.events:break
        v=event(w);clock+=event_clock(w);returns+=1
        if v is None:
            print(json.dumps({'halt_defined_steps':clock}));break
        w,k,c=normalize_d(v);returns+=k;clock+=c
        Fd.cache_clear();Gd.cache_clear()
if __name__=='__main__':main_d()
