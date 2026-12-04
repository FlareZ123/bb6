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

LB=[10**15,10**8,10**6,10**8,100000,100000,10000,10000,50]
DECR=[0,245760,61440,15360,3840,960,240,60,15]
CONST=1611376916
COEFF=[174061737604,8847510,2211990,553110,138390,34710,8790,2310,690]
CLOCK0=51940055122403325117

def word(xs):
    return cat(*[q for x in xs for q in (pair(2,2),pair(0,2,x))],3)

def certificate():
    xs=[Sym.var(i,b) for i,b in enumerate(LB)]
    w=word(xs);clock=returns=0
    for i in range(15):
        assert w[1]==3
        v=event(w)
        q,k,c=db.normalize_d(v)
        clock+=event_clock(w)+c;returns+=1+k
        w=q
    ys=[3*xs[0]+CONST]+[x-d for x,d in zip(xs[1:],DECR[1:])]
    assert w==word(ys)
    assert returns==6*xs[0]+4833147708
    assert clock==162*xs[0]*xs[0]+sum(a*x for a,x in zip(COEFF,xs))+CLOCK0
    print("All symbolic branch guards and 15-event word, clock and return identities proved.")

if __name__=="__main__":certificate()
