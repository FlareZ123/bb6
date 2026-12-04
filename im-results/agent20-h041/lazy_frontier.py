#!/usr/bin/env python3
"""Maximal certified countdown jumps without expanding huge integers."""
import argparse,json,sys
from cycle15_general import formulas,certify,advance,clear
from symbolic_cycle import word,gaps
from recursive_budget import kind
from expint import epow3,eparts,encode,decode
sys.set_int_max_str_digits(1000000)
def jump(d):
    a=gaps(d["word"])
    if a is None or len(a)<7:return
    r=len(a);lb,C,R,K,Q=formulas(r)
    if any(x<b for x,b in zip(a,lb)):return
    dec=[0]+[15*4**(r-1-i) for i in range(1,r)]
    n=1+min((x-b)//dd for x,b,dd in zip(a[1:],lb[1:],dec[1:]))
    certify(r)
    h=C//2;assert C%2==0;y=a[0]+h;p=epow3(n)
    sx=y*(p-1)//2-n*h
    sx2=y*y*(p*p-1)//8-y*h*(p-1)+n*h*h
    clock=d["clock"]+162*sx2+Q[0]*sx+n*K+sum(q*(n*x-dd*n*(n-1)//2) for q,x,dd in zip(Q[1:],a[1:],dec[1:]))
    returns=d["returns"]+6*sx+n*R
    return dict(event=d["event"]+15*n,word=word([p*y-h]+[x-n*dd for x,dd in zip(a[1:],dec[1:])]),clock=clock,returns=returns)
def read(path):
    with open(path) as f:d=json.load(f)
    if d.get("encoding")=="sparse-base3-v1":
        return dict(event=decode(d["event"]),word=(tuple((a,b,decode(n)) for a,b,n in d["word"][0]),d["word"][1]),clock=decode(d["clock"]),returns=decode(d["returns"]))
    return dict(event=d["event"],word=(tuple(tuple(r) for r in d["word"][0]),d["word"][1]),clock=d["clock"],returns=d["returns"])
def save(d,path):
    w=d["word"]
    q=dict(encoding="sparse-base3-v1",event=encode(d["event"]),clock=encode(d["clock"]),returns=encode(d["returns"]),word=None if w is None else ([[a,b,encode(n)] for a,b,n in w[0]],w[1]))
    with open(path,"w") as f:json.dump(q,f,separators=(",",":"),sort_keys=True)
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--start",default="frontier160000.json")
    p.add_argument("--steps",type=int,required=True)
    p.add_argument("--out")
    a=p.parse_args();d=read(a.start)
    for i in range(a.steps):
        q=jump(d)
        if q:
            print("jump",i+1,d["event"],q["event"],"clock terms",len(eparts(q["clock"])),flush=True);d=q
        else:
            w,k,c=advance(d["word"]);clear()
            d=dict(event=d["event"]+1,word=w,clock=d["clock"]+c,returns=d["returns"]+k)
            if w is None:print("HALT",d["event"],flush=True);break
            if kind(w)!="odd3":print("event",i+1,d["event"],kind(w),flush=True)
    print("frontier",d["event"],"clock terms",len(eparts(d["clock"])))
    if a.out:save(d,a.out)
if __name__=="__main__":main()
