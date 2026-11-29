#!/usr/bin/env python3
"""Check the compressed plan by replaying only direct gaps and checking all
macro endpoint tape words. The symbolic macro semantics must separately be
certified by Lean: this replay is computational evidence."""
import json,sys
from pathlib import Path
TABLE="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF"
SEED="199986596661866196199986596659658618618661966618665861866196186598618619965866586599965861861861866186586661961986599665865866596186199665961866596186659661830C8"
def ones(top,word):
    return {top-4*i-o for i,b in enumerate(word) for o in range(4) if int(b,16)&(8>>o)}
def gap(q,h,a,k):
    for _ in range(k):
        i=6*q+3*(h in a)
        w,d,p=TABLE[i:i+3]
        assert w!='-',(q,h)
        if w=='1':a.add(h)
        else:a.discard(h)
        h+=1 if d=='R' else -1;q=ord(p)-65
    return q,h,a
def packed(q,h,a):
    lo=min(a|{h});hi=max(a|{h})
    return dict(q=q,h=h,lo=lo,bits="".join("1" if x in a else "0" for x in range(lo,hi+1)))
def main(path,output):
    p=json.load(open(path));q=h=t=0;a=set();cert=[]
    for r in p["macros"]:
        d=r["start"]-t;assert d>=0
        if d:
            old=packed(q,h,a);q,h,a=gap(q,h,a,d);cert.append(dict(start=t,end=r["start"],before=old,after=packed(q,h,a)))
        assert q==1 and h==r["head"],(r,q,h)
        m,n=r["mode"],r["n"];top=h+m;pref="330"*m+"6"*n
        assert a==ones(top,pref+r["initial"]),(r,packed(q,h,a))
        if r["kind"]=="full":
            h+=4;a=ones(h+m,"330"*m+"6"*(n+1)+r["final"])
        else:
            q=r["q"]//4;h=top-4*r["block"]-r["q"]%4
            a=ones(top,r["controller"]+r["final"])
        t=r["end"]
    d=p["limit"]-t;assert d>=0
    if d:
        old=packed(q,h,a);q,h,a=gap(q,h,a,d);cert.append(dict(start=t,end=p["limit"],before=old,after=packed(q,h,a)))
    assert q==1 and h==637 and a==ones(h,"6"*10+SEED),(q,h,packed(q,h,a))
    assert sum(r["end"]-r["start"] for r in cert)==p["primitive"]
    Path(output).write_text(json.dumps(cert,separators=(",",":"))+"\n")
    print(f"validated {len(p['macros'])} macro junctions, {len(cert)} direct gaps, {p['primitive']} direct steps")
if __name__=="__main__":main(*sys.argv[1:])
