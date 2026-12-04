#!/usr/bin/env python3
"""Exact symbolic execution over independent nonnegative integer variables.
A branch with an unproved sign or nonintegral symbolic floor raises.
No random testing or extrapolation is used to establish the family identity.
"""
import deficit_budget as db
from recursive_budget import cat,pair,event,event_clock
from functools import lru_cache

class Indeterminate(Exception): pass
class Sym:
    def __init__(self,a=0):
        if isinstance(a,Sym):self.d=a.d
        elif isinstance(a,int):self.d=() if a==0 else (((),a),)
        else:self.d=tuple(sorted((tuple(k),v) for k,v in a.items() if v))
    @classmethod
    def var(cls,i,lower):return cls({():lower,(i,):1})
    def __repr__(self):return "Sym"+str(self.d)
    def __hash__(self):return hash(dict(self.d).get((),0)) if all(k==() for k,v in self.d) else hash(self.d)
    def __add__(self,o):
        z=dict(self.d)
        for k,v in Sym(o).d:z[k]=z.get(k,0)+v
        return Sym(z)
    __radd__=__add__
    def __neg__(self):return Sym({k:-v for k,v in self.d})
    def __sub__(self,o):return self+-Sym(o)
    def __rsub__(self,o):return Sym(o)+-self
    def __mul__(self,o):
        z={}
        for k,v in self.d:
            for j,w in Sym(o).d:
                key=tuple(sorted(k+j));z[key]=z.get(key,0)+v*w
        return Sym(z)
    __rmul__=__mul__
    def __floordiv__(self,b):
        if not isinstance(b,int):b=b.__index__()
        if any(k and v%b for k,v in self.d):raise Indeterminate("floor",self,b)
        return Sym({k:v//b for k,v in self.d})
    def __mod__(self,b):return self-(self//b)*b
    def __index__(self):
        if any(k for k,v in self.d):raise Indeterminate("index",self)
        return dict(self.d).get((),0)
    def __eq__(self,o):
        if not isinstance(o,(Sym,int)):return False
        a=self-Sym(o)
        if not a.d:return True
        c=dict(a.d).get((),0)
        if c>0 and all(v>=0 for k,v in a.d) or c<0 and all(v<=0 for k,v in a.d):return False
        raise Indeterminate("eq",self,o)
    def __lt__(self,o):
        a=self-Sym(o);c=dict(a.d).get((),0)
        if c<0 and all(v<=0 for k,v in a.d):return True
        if c>=0 and all(v>=0 for k,v in a.d):return False
        raise Indeterminate("lt",self,o)
    def __le__(self,o):return not Sym(o)<self
    def __gt__(self,o):return Sym(o)<self
    def __ge__(self,o):return not self<Sym(o)
    def __bool__(self):return not self==0

Fd_base=db.Fd;Gd_base=db.Gd
@lru_cache(maxsize=200000)
def Fd(w,n):
    if isinstance(n,Sym) and any(k for k,v in n.d):
        z=Fd(w,None)
        if z[1]<=n:return z
    return Fd_base(w,n)
@lru_cache(maxsize=200000)
def Gd(u,n):
    if isinstance(n,Sym) and any(k for k,v in n.d):
        z=Gd(u,None)
        if z[1]<=n:return z
    return Gd_base(u,n)
db.Fd=Fd;db.Gd=Gd

# (lower bounds, leading additive constant, root-return constant,
#  primitive-clock constant, primitive-clock linear coefficients)
FAMILIES={
  11:([10**13,8388708,2097252,524388,131172,32868,8292,2148,612,228,132],25730263316,77175061308,13248113127398040204777,[2779396920964,141557910,35389590,8847510,2211990,553110,138390,34710,8790,2310,690]),
  7:([10**9,32868,8292,2148,612,228,132],103946516,311778108,215032411661472657,[11228288644,553110,138390,34710,8790,2310,690]),
  8:([10**9,131172,32868,8292,2148,612,228,132],405432596,1216052028,3284405948572333095,[43794978436,2211990,553110,138390,34710,8790,2310,690]),
  9:([10**15,10**8,10**6,10**8,100000,100000,10000,10000,50],1611376916,4833147708,51940055122403325117,[174061737604,8847510,2211990,553110,138390,34710,8790,2310,690]),
  10:([10**12,2097252,524388,131172,32868,8292,2148,612,228,132],6435154196,19301530428,828613132236728104275,[695128774276,35389590,8847510,2211990,553110,138390,34710,8790,2310,690])
}
def dec(r):return [0]+[15*4**(r-1-i) for i in range(1,r)]
def word(xs):
    return cat(*[q for x in xs for q in (pair(2,2),pair(0,2,x))],3)
def gaps(w):
    rs,t=w
    if t!=3 or not rs or len(rs)%2:return None
    if any(rs[i]!=(2,2,1) or rs[i+1][:2]!=(0,2) for i in range(0,len(rs),2)):return None
    return [rs[i+1][2] for i in range(0,len(rs),2)]
def certificate(r):
    lb,C,R,C0,Q=FAMILIES[r];decr=dec(r)
    xs=[Sym.var(i,b) for i,b in enumerate(lb)]
    w=word(xs);clock=returns=0
    for i in range(15):
        assert w[1]==3
        v=event(w)
        q,k,c=db.normalize_d(v)
        clock+=event_clock(w)+c;returns+=1+k
        w=q
    ys=[3*xs[0]+C]+[x-d for x,d in zip(xs[1:],decr[1:])]
    assert w==word(ys)
    assert returns==6*xs[0]+R
    assert clock==162*xs[0]*xs[0]+sum(a*x for a,x in zip(Q,xs))+C0
    print("All symbolic branch guards and 15-event word, clock and return identities proved for r =",r)
def jump(i,w,clock,returns,max_cycles=None):
    a=gaps(w)
    if a is None or len(a) not in FAMILIES:return None
    r=len(a);lb,C,R,C0,Q=FAMILIES[r];decr=dec(r)
    if any(x<b for x,b in zip(a,lb)):return None
    n=1+min((x-b)//d for x,b,d in zip(a[1:],lb[1:],decr[1:]))
    if max_cycles is not None:n=min(n,max_cycles)
    if not n:return None
    h=C//2;assert C%2==0;y=a[0]+h;p=3**n
    sx=y*(p-1)//2-n*h
    sx2=y*y*(p*p-1)//8-y*h*(p-1)+n*h*h
    clock+=162*sx2+Q[0]*sx+n*C0+sum(q*(n*x-d*n*(n-1)//2) for q,x,d in zip(Q[1:],a[1:],decr[1:]))
    returns+=6*sx+n*R
    a=[p*y-h]+[x-n*d for x,d in zip(a[1:],decr[1:])]
    return i+15*n,word(a),clock,returns

if __name__=="__main__":
    for r in FAMILIES:certificate(r)
