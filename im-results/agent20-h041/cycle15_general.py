#!/usr/bin/env python3
"""Parametric candidate 15-cycle, certified separately at each dimension.
Replays the exact numeric frontier using only accepted coefficientwise guards.
No universal-in-r theorem is assumed."""
import argparse, json, hashlib, sys, time
import deficit_budget as db
from recursive_budget import cat,pair,event,event_clock,kind
from symbolic_cycle import Sym,Fd,Gd,Fd_base,Gd_base,word,gaps
sys.set_int_max_str_digits(1000000)

def clear():
    for f in (Fd,Gd,Fd_base,Gd_base):f.cache_clear()

def formulas(r):
    h=4**(r-1)
    C=24535*h+3451156
    R=73590*h+10353468
    K=12046150044*h*h+3081104985506*h+311344384241527+150*r
    Q=[2650284*h+372725380]+[540*4**(r-1-i)+150 for i in range(1,r)]
    lb=[10**6*h]+[32*4**(r-1-i)+100 for i in range(1,r)]
    return lb,C,R,K,Q

def advance(w):
    v=event(w)
    if v is None:return None,1,event_clock(w)
    q,k,c=db.normalize_d(v)
    return q,1+k,c+event_clock(w)

certified=set()
def certify(r):
    if r in certified:return
    lb,C,R,K,Q=formulas(r)
    xs=[Sym.var(i,b) for i,b in enumerate(lb)]
    w=word(xs);clock=returns=0
    try:
        for i in range(15):
            assert w[1]==3
            w,k,c=advance(w);returns+=k;clock+=c
        ys=[3*xs[0]+C]+[x-15*4**(r-1-i) for i,x in enumerate(xs[1:],1)]
        assert w==word(ys)
        assert returns==6*xs[0]+R
        assert clock==162*xs[0]*xs[0]+sum(a*x for a,x in zip(Q,xs))+K
        certified.add(r)
    finally:clear()

def jump(d,limit):
    w=d["word"]
    a=gaps(w)
    if a is None:return
    r=len(a)
    if r<7:return
    lb,C,R,K,Q=formulas(r)
    if any(x<b for x,b in zip(a,lb)):return
    dec=[0]+[15*4**(r-1-i) for i in range(1,r)]
    n=min(limit,1+min((x-b)//dd for x,b,dd in zip(a[1:],lb[1:],dec[1:])))
    if n<1:return
    certify(r)
    h=C//2;assert C%2==0;y=a[0]+h;p=3**n
    sx=y*(p-1)//2-n*h
    sx2=y*y*(p*p-1)//8-y*h*(p-1)+n*h*h
    clock=d["clock"]+162*sx2+Q[0]*sx+n*K+sum(q*(n*x-dd*n*(n-1)//2) for q,x,dd in zip(Q[1:],a[1:],dec[1:]))
    returns=d["returns"]+6*sx+n*R
    return dict(event=d["event"]+15*n,word=word([p*y-h]+[x-n*dd for x,dd in zip(a[1:],dec[1:])]),clock=clock,returns=returns)

def decode(w):return tuple(tuple(r) for r in w[0]),w[1]

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--certify",nargs="*",type=int)
    p.add_argument("--start",default="frontier14038.json")
    p.add_argument("--until",type=int,default=160000)
    p.add_argument("--out")
    args=p.parse_args()
    if args.certify is not None:
        for r in args.certify:certify(r);print("certified",r,flush=True)
        return
    with open(args.start) as f:d=json.load(f)
    if isinstance(d,list):d=d[-1]
    d={k:d[k] for k in ("event","word","clock","returns")}
    d["word"]=decode(d["word"])
    while d["event"]<args.until:
        # The earlier numeric prefixes through 16000 were evaluated one event at a time.
        j=jump(d,(args.until-d["event"])//15) if d["event"]>=16000 else None
        if j:
            print("jump",d["event"],j["event"],"dimension",len(gaps(d["word"])),flush=True);d=j
        else:
            w,k,c=advance(d["word"]);clear()
            d=dict(event=d["event"]+1,word=w,clock=d["clock"]+c,returns=d["returns"]+k)
            if w is None:print("HALT",d["event"]);break
            if kind(w)!="odd3":print("event",d["event"],kind(w),flush=True)
    s=json.dumps(d,sort_keys=True,separators=(",",":"))
    print("frontier",d["event"],"sha256",hashlib.sha256(s.encode()).hexdigest())
    if args.out:
        with open(args.out,"w") as f:f.write(s+"\n")

if __name__=="__main__":main()
