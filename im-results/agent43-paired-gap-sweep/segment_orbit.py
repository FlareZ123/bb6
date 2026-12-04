#!/usr/bin/env python3
"""Exact-integer exploratory macro evaluator for paired-gap RA/LB/RD literals.

Not a Lean decision certificate. All counts use unbounded integers; compressed
patterns can encode exponentially many separators. A budget exit is UNKNOWN.
Use --check for deterministic primitive and noncompressed macro comparisons.
"""
from dataclasses import dataclass, field
from functools import lru_cache
import argparse, random, time

T0=((1,1,1),(0,1,2),(1,-1,2),(0,-1,3),(1,1,0),(0,-1,1),(1,-1,4),(0,1,0),None,(1,-1,5),(0,-1,2),None)
Ts=[T0[:8]+(e,)+T0[9:] for e in [(1,1,0),(1,-1,1),(1,1,3)]]
def bits(w): return int(w[::-1],2) if w else 0
def word(u): return bin(u)[2:][::-1] if u else ''
def scan(v,p,u,w,cap=100000):
    r=bits(w); h=0
    for i in range(cap):
        if h==len(w): return (p,u,i)
        t=Ts[v][p*2+(r&1)]
        if t is None: return (None,u,i)
        b,d,p=t
        if d==1: u=(u<<1)|b;r>>=1;h+=1
        else: r=((r>>1)<<2)|(b<<1)|(u&1);u>>=1;h-=1
    return (-1,u,cap)
def terminal(v,ws,cap=1000000):
    return scan(v,1,bits(ws[1:]),ws[:1],cap)
def signed(w):
    a=0;out=[];i=0
    while i<len(w):
        if w.startswith('01',i):a+=1;i+=2
        else:out.append((a,w[i]));a=0;i+=1
    return tuple(out),a

@dataclass(frozen=True,slots=True)
class SW:
    blocks:tuple=()
    t:int=0
    N:int=field(init=False,compare=False)
    A:int=field(init=False,compare=False)
    good:bool=field(init=False,compare=False)
    allpos:bool=field(init=False,compare=False)
    def __post_init__(self):
        N=A=0;good=pos=True
        for j,(pat,k) in enumerate(self.blocks):
            N+=len(pat)*k;A+=sum(a for a,b in pat)*k
            pos=pos and all(b==1 for a,b in pat)
            good=good and all(b==1 and (a>=2 or (j==0 and i==0 and k==1)) for i,(a,b) in enumerate(pat))
        object.__setattr__(self,'N',N);object.__setattr__(self,'A',A)
        object.__setattr__(self,'good',good);object.__setattr__(self,'allpos',pos)
    def len(self):return 2*(self.A+self.t)+self.N
    def empty(self):return self.N==0 and self.t==0
    def first(self):return self.blocks[0][0][0] if self.N else None
    def alt(self):return self.first()[0] if self.N else self.t
    def addpat(self,pat,k=1):
        if not k or not pat:return self
        pat=tuple(pat)
        if self.blocks and self.blocks[0][0]==pat:
            return SW(((pat,k+self.blocks[0][1]),)+self.blocks[1:],self.t)
        return SW(((pat,k),)+self.blocks,self.t)
    def addmark(self,a,b):return self.addpat(((a,b),))
    def popmark(self):
        pat,k=self.blocks[0];rest=self.blocks[1:]
        if k>1:rest=((pat,k-1),)+rest
        if len(pat)>1:rest=((pat[1:],1),)+rest
        return pat[0],SW(rest,self.t)
    def ax(self,k):
        if not k:return self
        if self.N==0:return SW((),self.t+k)
        (a,b),w=self.popmark();return w.addmark(a+k,b)
    def dx(self,k):
        if self.alt()<k:raise ValueError(('dx',k,self.alt()))
        return self.ax(-k)
    def pb(self,b):
        if b:return self.addmark(0,1)
        if self.empty():return self
        if self.first()==(0,1):
            _,w=self.popmark();return w.ax(1)
        return self.addmark(0,0)
    def pop(self):
        if self.empty():return 0,self
        if self.alt():return 0,self.dx(1).pb(1)
        (a,b),w=self.popmark();return b,w
    def drop(self,n):
        t=self
        for _ in range(n):_,t=t.pop()
        return t
    def prefix(self,n):
        t=self;out=''
        for _ in range(n):b,t=t.pop();out+=str(b)
        return out
    def pre(self,s):
        t=self
        for b in reversed(s):t=t.pb(int(b))
        return t
    def pure1(self):return self.N==1 and self.first()==(0,1)
    def gap1(self):
        if self.N<2 or self.first()!=(0,1):return False
        return self.popmark()[1].good
    def withtail(self,t):return SW(self.blocks,t)
    def string(self,cap=10000):
        if self.len()>cap:raise ValueError('long')
        return ''.join((''.join('01'*a+str(b) for a,b in pat))*k for pat,k in self.blocks)+'01'*self.t
    def markers(self,cap=10000):
        if self.N>cap:raise ValueError('many')
        return tuple(z for pat,k in self.blocks for _ in range(k) for z in pat)
    @staticmethod
    def from_str(s):
        ds,t=signed(s.rstrip('0'))
        return SW(((tuple((a,int(b)) for a,b in ds),1),) if ds else (),t)
    @staticmethod
    def one(m):return SW(((( (0,1), ),1),),m)

def s_carry(v,k):
    A,m,c=(True,1,5) if v==0 else ((True,3,17) if v==1 else (False,1,5))
    t=k//2
    c+=t*(8*m+(36 if A else 28))+16*t*(t-1);m+=4*t
    if k%2:
        if A:m+=1;c+=6;A=False
        else:c+=8*m+22;m+=3;A=True
    return (0 if A else 1),SW.one(m),c

# Affine long J-X wrapper block, at current p and first gap f.
# Returns p', f', inserted internal gap, dL, dR=1, dTail, A,B,C cost coefficients.
def long_block(p,f,h):
    inserted=f+(6 if p==1 else 0)
    f2=6 if p==0 else 0
    ca,cb,cc=4,20,48 if p==0 else 28
    dl,dr,dt=9,1,2
    k=h//2
    if k:
        ca+=4*k;cb+=20*k;cc+=k*(4*dl+20*dr+(32 if p==0 else 24))+16*k*(k-1)
        dl+=8*k;dt+=2*k;f2+=6*k
    if h%2:
        if p==0:
            cc+=6;dl+=2;f2+=1;p=1
        else:
            ca+=4;cb+=20;cc+=4*dl+20*dr+18;dl+=6;dt+=2;f2+=5;p=0
    return p,f2,inserted,dl,dr,dt,ca,cb,cc

def cycle_spec(p,f,hs):
    dl=dr=dt=ca=cb=cc=0; ins=[]
    for h in hs:
        p,f,g,al,ar,at,a,b,c=long_block(p,f,h)
        ca+=a;cb+=b;cc+=a*dl+b*dr+c
        dl+=al;dr+=ar;dt+=at
        ins.append((g,1))
    return p,f,tuple(reversed(ins)),dl,dr,dt,ca,cb,cc

def make_seg_engine(v,call_cap=200000,seg_cap=50000,bulk=True):
    nc=0
    def budget(w):
        nonlocal nc
        nc+=1
        if nc>call_cap or len(w.blocks)>seg_cap:raise TimeoutError((nc,len(w.blocks),w.N,w.len()))
    def purewrap(p,w,a):
        m=w.t;k=a//2
        n=k*(8*m+(36 if p==0 else 28))+16*k*(k-1);m+=4*k
        if a%2:
            if p==0:m+=1;n+=6;p=1
            else:n+=8*m+22;m+=3;p=0
        return p,SW.one(m),n
    def change_first(w,delta,tail):
        _,s=w.popmark();(f,b),t=s.popmark()
        return t.withtail(tail).addmark(f+delta,b).addmark(0,1)
    def xwrap(p,w,a):
        cost=0
        while a:
            budget(w)
            if p==2:return p,w.ax(a),cost+4*a
            if w.pure1():
                p,w,n=purewrap(p,w,a);return p,w,cost+n
            if w.gap1():
                k=min(a//2,w.t//2)
                if k:
                    L=w.len();rank=w.N-1
                    cost+=k*(4*L+20*rank+(32 if p==0 else 24))+16*k*(k-1)
                    w=change_first(w,6*k,w.t-2*k);a-=2*k
                    if not a:break
                if p==0:
                    w=change_first(w,1,w.t);p=1;cost+=6;a-=1;continue
                if w.t>=2:
                    cost+=4*w.len()+20*(w.N-1)+18
                    w=change_first(w,5,w.t-2);p=0;a-=1;continue
            p,w,n=ms(p,w,'01');cost+=n+2;a-=1
        return p,w,cost
    def jwrap(p,w):
        budget(w)
        if p==2:return p,w.addmark(2,1),20
        if w.pure1():
            if p==1:return 1,w.withtail(w.t+4).addmark(0,1),4*w.len()+28
            if w.t>=2:
                return 0,SW((),w.t-2).addmark(6,1).addmark(0,1),4*w.len()+48
        if w.gap1() and w.t>=2:
            _,s=w.popmark();(f,b),t=s.popmark()
            if p==1 or f>=2:
                n=4*w.len()+20*(w.N-1)+(48 if p==0 else 28)
                return p,t.withtail(w.t-2).addmark(f+(6 if p==1 else 0),1).addmark(6 if p==0 else 0,1).addmark(0,1),n
        p,w,n=ms(p,w,'00110');return p,w,n+5
    def apply_spec(w,spec,count=1):
        p,f,ins,dl,dr,dt,ca,cb,cc=spec
        _,s=w.popmark();_,t=s.popmark()
        L=w.len();rank=w.N-1
        cost=count*(ca*L+cb*rank+cc)+(ca*dl+cb*dr)*count*(count-1)//2
        z=t.withtail(w.t-dt*count).addpat(ins,count).addmark(f,1).addmark(0,1)
        assert z.len()==L+dl*count and z.N==w.N+dr*count
        return p,z,cost
    def pattern_wrap(p,w,pat,count):
        hs=tuple(a-2 for a,b in reversed(pat))
        cost=0
        while count:
            budget(w)
            if p==2:return 2,w.addpat(pat,count),cost+count*sum(20+4*h for h in hs)
            if bulk and w.gap1():
                _,s=w.popmark();f=s.first()[0]
                if p==1 or f>=2:
                    spec=cycle_spec(p,f,hs)
                    if w.t>=spec[5]:
                        if spec[0]==p and spec[1]==f:
                            k=min(count,w.t//spec[5])
                            p,w,n=apply_spec(w,spec,k);cost+=n;count-=k;continue
                        if count>=2:
                            spec2=cycle_spec(p,f,hs+hs)
                            if spec2[0]==p and spec2[1]==f and w.t>=spec2[5]:
                                k=min(count//2,w.t//spec2[5])
                                p,w,n=apply_spec(w,spec2,k);cost+=n;count-=2*k;continue
                        p,w,n=apply_spec(w,spec);cost+=n;count-=1;continue
            for h in hs:
                p,w,n=jwrap(p,w);cost+=n
                p,w,n=xwrap(p,w,h);cost+=n
            count-=1
        return p,w,cost
    def lastpop(w):
        pat,k=w.blocks[-1];rest=w.blocks[:-1]
        if k>1:rest+=((pat,k-1),)
        if len(pat)>1:rest+=((pat[:-1],1),)
        return pat[-1],SW(rest,w.t)
    @lru_cache(maxsize=12000)
    def be(w):
        budget(w)
        if w.N==0:return 2,SW((),w.t+1),4*w.t+3
        if w.good:
            if w.t:
                return 2,w.ax(2).withtail(w.t-1),2*w.len()+10*w.N+3
            if w.N==1:return s_carry(v,w.alt())
            (a0,_),s=w.popmark()
            (aL,_),mid=lastpop(s)
            p,u,cost=s_carry(v,aL-2)
            for pat,k in reversed(mid.blocks):
                p,u,n=pattern_wrap(p,u,pat,k);cost+=n
            p,u,n=jwrap(p,u);cost+=n
            p,u,n=xwrap(p,u,a0);return p,u,cost+n
        frames=[]
        while True:
            budget(w)
            if w.good:
                p,u,n=be(w);break
            a=w.alt();t=w.dx(a)
            if a:frames.append(('X',a));w=t
            pr=t.prefix(5)
            if pr.startswith('00'):p,u,n=2,t.drop(2).ax(1),3;break
            if pr.startswith('11'):p,u,n=1,t.drop(2).pre('10'),3;break
            if pr.startswith('100'):
                if v==0:p,u,n=0,t.drop(3).pre('101'),5;break
                if v==2:p,u,n=1,t.drop(3).pre('101'),5;break
                prr=terminal(v,t.string(),cap=300000)
                if prr[0] is None:raise ValueError(('prepared halt',t))
                if prr[0]==-1:raise TimeoutError
                p,u,n=prr[0],SW.from_str(word(prr[1])),prr[2];break
            if pr.startswith('1011'):raise ValueError(('prepared F1',t))
            if pr=='10100':p,u,n=2,t.drop(5).pre('01011'),19;break
            if pr=='10101':frames.append(('J',1));w=t.drop(5);continue
            raise RuntimeError(pr)
        cost=n
        for typ,a in reversed(frames):
            if typ=='X':p,u,n=xwrap(p,u,a);cost+=n
            else:p,u,n=jwrap(p,u);cost+=n
        return p,u,cost
    def ms(p,u,w):
        cost=0
        for b in map(int,w):
            budget(u)
            if p==0:u=u.pb(1-b);p=1 if b==0 else 2;cost+=1
            elif p==2 and b==0:u=u.pb(1);p=0;cost+=1
            elif p==2:
                p,u,n=be(u);cost+=1+n
                p,u,m=ms(p,u,'0');cost+=m
            elif p==1:
                p,u,n=be(u.pb(b));cost+=n
            else:raise ValueError(p)
        return p,u,cost
    return be,ms,xwrap,pattern_wrap

def double_ok_s(w):
    if w.N<2 or w.first()!=(0,1):return False
    _,u=w.popmark()
    return u.first()==(0,1) and u.good
def epoch_s(w):
    t=w.t; _,u=w.popmark();_,g=u.popmark()
    cost=t*(21+4*t+4*g.A+12*g.N)+10*t*(t-1)
    return g.withtail(0).addpat(((3,1),),t).addpat(((0,1),),2),cost
def one_section(v,be,w):
    p,u,n=be(w.pb(0))
    if p==0:u=u.pb(1);n+=1
    elif p==2:u=u.pre('11');n+=2
    return u,n
def authentic_s(v,seed,cap=100,call_cap=200000,seg_cap=50000,wall=30):
    be,ms,xwrap,pwrap=make_seg_engine(v,call_cap,seg_cap)
    w=SW.from_str('11'+'01'*seed)
    st=10 if seed==2 else 5
    log=[(0,st,w,'seed')]
    begin=time.monotonic()
    for i in range(1,cap+1):
        try:
            if double_ok_s(w) and w.t>0:w,n=epoch_s(w);label='epoch'
            else:w,n=one_section(v,be,w);label='boundary'
        except (OverflowError,TimeoutError,RecursionError,ValueError) as e:
            return log,(type(e).__name__,str(e)[:1000])
        st+=n
        log.append((i,st,w,label))
        if wall and time.monotonic()-begin>wall:return log,('wall',)
    return log,('done',)

def check():
    rng=random.Random(43)
    primitive=patterns=0
    for v in (0,2):
        for i in range(300):
            w=''.join(rng.choices(['01','10101'],k=rng.randrange(9)))+rng.choice(['1','01','00','101'])
            p,u,n=terminal(v,w,200000)
            if p not in (0,1,2):continue
            be,*_=make_seg_engine(v)
            try:q,z,m=be(SW.from_str(w))
            except TimeoutError:continue
            assert (q,z.string(1000000),m)==(p,word(u),n),(v,w)
            primitive+=1
        for i in range(100):
            p=rng.randrange(2)
            w='1'+'01'*rng.randrange(2,20)+'1'+'01'*100
            pat=tuple((rng.randrange(2,7),1) for _ in range(rng.randrange(1,4)))
            k=rng.randrange(1,8)
            *_,f=make_seg_engine(v)
            *_,g=make_seg_engine(v,bulk=False)
            try:q,z,m=f(p,SW.from_str(w),pat,k);q2,z2,m2=g(p,SW.from_str(w),pat,k)
            except TimeoutError:continue
            assert (q,z.string(1000000),m)==(q2,z2.string(1000000),m2),(v,p,w,pat,k)
            patterns+=1
    print('primitive comparisons',primitive,'pattern comparisons',patterns)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--variant',choices=['RA','LB','RD'],default='RD')
    ap.add_argument('--seed',type=int,choices=[1,2],default=1)
    ap.add_argument('--epochs',type=int,default=40)
    ap.add_argument('--calls',type=int,default=200000)
    ap.add_argument('--wall',type=float,default=0)
    ap.add_argument('--check',action='store_true')
    a=ap.parse_args()
    if a.check:check()
    else:
        log,err=authentic_s(['RA','LB','RD'].index(a.variant),a.seed,a.epochs,a.calls,wall=a.wall)
        for i,st,w,label in log:
            print(i,st,w.N,w.t,w.len(),len(w.blocks),label)
        print('stop',err)
