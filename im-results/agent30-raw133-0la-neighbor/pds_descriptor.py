#!/usr/bin/env python3
"""Generalize Agent30's exact-stack P-automaton discovery to non-window
summaries. Output is an explicitPair FAR descriptor, never a proof.
The existing JS replay independently computes closure and Lean checks it."""
import argparse
import json
from f17_pushdown import Summary, window, saturate, reverse_determinize, pair_closure

def rle(n, c, m):
    def push(z, b):
        bit, rs = z
        if bit != b: return b, (1,) + rs[:n-1]
        if rs[0] == 0: return z
        return b, ((rs[0]+1 if rs[0] < c+m-1 else c),) + rs[1:]
    return Summary(push, (0,(0,)))

def block_rle(width, n, c, m):
    def push(z, b):
        k,v,rs = z
        if not k and not rs and not v and not b: return z
        a = 2*v+b
        if k+1 < width: return k+1,a,rs
        if rs and rs[0][0] == a:
            j=rs[0][1]
            return 0,0,((a,j+1 if j<c+m-1 else c),)+rs[1:]
        return 0,0,((a,1),)+rs[:n-1]
    return Summary(push,(0,0,()))

def phase(w,n,c,m):
    def push_block(rs,v):
        if not rs and not v: return ()
        if rs and rs[0][0]==v:
            j=rs[0][1]
            return ((v,j+1 if j<c+m-1 else c),)+rs[1:]
        return ((v,1),)+rs[:n-1]
    def push(x,b):
        v,rs=x[-1]
        return ((0,push_block(rs,2*v+b)),)+tuple((2*v+b,rs) for v,rs in x[:-1])
    return Summary(push,tuple((0,()) for _ in range(w)))

MAKERS={"gram":window,"rle":rle,"blockRle":block_rle,"phaseBlocks":phase}

def descriptor(table,spec,reverse=False,cap=300000):
    t=table.translate(str.maketrans("RL","LR")) if reverse else table
    make=lambda:MAKERS[spec[0]](*spec[1:])
    edges,final=saturate(t,make(),cap=cap)
    left,right=make(),reverse_determinize(edges,final)
    n,e=pair_closure(t,left,right,cap=cap)
    dl,dr=left.delta(),right.delta()
    if reverse: dl,dr=dr,dl
    return {"table":table,"abstract":spec,"reverse":reverse,
            "result":["far",["explicitPair",dl,dr],200000],
            "counts":[len(dl)//2,len(dr)//2,n,e],
            "nfa_nodes":len(edges)}

CASES=[
    ("1RB0RB1RC0LE0RD1LF1LE0RC0LA---0LF0LB",["gram",2],True,54),
    ("1RB0RB1RC---0RD1LF1LE0RC0LA0LB0LF0LE",["gram",3],True,200),
    ("1RB0RA1RC0LF0RD1RA1LE---0LA1RB1LE1LF",["rle",3,3,3],False,278),
    ("1RB0RA1RC0RF0RD1LB1LE---0LA1LD0LD0RF",["rle",1,1,2],True,74),
    ("1RB0RA1RC0RF0RD1LF1LE---0LA1LD0LD0RB",["gram",2],True,148),
    ("1RB0RA1RC0RF0RD1LF1LE---0LA1LD0LD0RF",["rle",1,1,2],True,74),
]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--table");p.add_argument("--spec",help="JSON descriptor")
    p.add_argument("--reverse",action="store_true");p.add_argument("--cap",type=int,default=300000)
    a=p.parse_args()
    if a.table:
        print(json.dumps(descriptor(a.table,json.loads(a.spec),a.reverse,a.cap)))
    else:
        for t,s,r,n in CASES:
            d=descriptor(t,s,r,a.cap)
            assert d["counts"][2]==n,d
            print(json.dumps(d),flush=True)
