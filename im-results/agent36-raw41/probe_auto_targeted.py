#!/usr/bin/env python3
"""Targeted one-parameter AutoPump search from a concrete periodic tape family."""
from __future__ import annotations
import argparse
import json
import sys
import time
from pathlib import Path

sys.setrecursionlimit(50000)
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"agent46-raw13-cut"))
from autoword import Word,C,step,symbolic

def parse_word(x):
    if isinstance(x,str):
        return Word(x)
    assert isinstance(x,list) and len(x)==3, x
    return Word(x[0],x[1],parse_word(x[2]))

def serial_word(w):
    if not w.block:
        return w.pre
    return [w.pre,w.block,serial_word(w.post)]

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--leaf",type=int,required=True)
    p.add_argument("--table",required=True)
    p.add_argument("--entry",type=int,required=True)
    p.add_argument("--q",type=int,required=True)
    p.add_argument("--left",required=True,help="JSON literal or [pre,block,post]")
    p.add_argument("--right",required=True,help="JSON literal or [pre,block,post]")
    p.add_argument("--seconds",type=int,default=300)
    p.add_argument("--maxsteps",type=int,default=10000)
    p.add_argument("--maxsweeps",type=int,default=100)
    p.add_argument("--maxinc",type=int,default=16)
    p.add_argument("--max-sweep-steps",type=int,default=1000)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    t=a.table.replace("_","")
    f=C(a.q,parse_word(json.loads(a.left)),parse_word(json.loads(a.right)))
    z=(0,"","")
    for _ in range(a.entry):
        z=step(t,z)
        if z is None:
            raise SystemExit(f"blank run hit a hole before entry {a.entry}")
    assert z==f.concrete(0),(z,f.concrete(0))
    start=time.monotonic()
    try:
        res=symbolic(t,f,maxsteps=a.maxsteps,maxsweeps=a.maxsweeps,
          maxinc=a.maxinc,max_sweep_steps=a.max_sweep_steps,
          deadline=start+a.seconds)
    except RecursionError:
        res=None
    elapsed=time.monotonic()-start
    result={"leaf":a.leaf,"found":False,"seconds":elapsed,"entry":a.entry,
      "family":[a.q,serial_word(f.l),serial_word(f.r)]}
    if res:
        inc,path,cost=res
        ops=[];plain=0
        for _,_,info in path:
            if info is None:
                plain+=1
                continue
            if plain:
                ops.append(plain);plain=0
            d,lp,rp,I,O,k,L,R=info
            if d=="L":
                lp,rp,L,R=rp,lp,R,L
            ops.append([d,lp,rp,I,O,serial_word(L),serial_word(R),k])
        if plain:ops.append(plain)
        result["found"]=True
        result["fixture"]={"table":a.table,"entry":a.entry,
          "family":[a.q,serial_word(f.l),serial_word(f.r)],
          "inc":inc,"ops":ops,"a":cost[0],"b":cost[1]}
        result["end"]=a.entry+cost[1]
        print("AUTO_CANDIDATE",json.dumps(result),flush=True)
    else:
        print("NO_TARGETED_AUTOPUMP",json.dumps(result),flush=True)
    a.out.parent.mkdir(parents=True,exist_ok=True)
    a.out.write_text(json.dumps(result,indent=2)+"\\n")

if __name__=="__main__":
    main()
