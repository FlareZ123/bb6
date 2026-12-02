#!/usr/bin/env python3
"""Synthesize a full-tape regular invariant for exact OLF1RA leaf 874.

The marker stands immediately after the scanned bit. All rewrites preserve
the length and unique marker. Left/right zero padding is allowed.
No SAT status is a proof: emitted finite matrices must pass independent
checking and a source-level bridge.
"""
from functools import lru_cache
import argparse, json, time
from pathlib import Path
from z3 import BitVec, BitVecVal, Extract, If, SolverFor, sat

TABLE="1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB"
RULES=[("11B","B01",2),("101B","B000",5),("001B","110B",6),
       ("0B00","100D",2),("0B01","101D",2),("0D","D1",1),
       ("1D00","010D",2),("1D01","011D",2),
       ("1D10","110B",4),("1D11","111B",4)]
INITIAL="10B"
BAD="0B1"

def independent_check(L,R,edges,back):
    def rel(w):
        a,b=w.split("B") if "B" in w else w.split("D")
        marker="B" if "B" in w else "D"
        out=[]
        for i in range(L):
            v={i}
            for c in a:
                v={k for j in v for k in range(L) if edges["L"+c][j]>>k&1}
            v={k for j in v for k in range(R) if edges[marker][j]>>k&1}
            for c in b:
                v={k for j in v for k in range(R) if edges["R"+c][j]>>k&1}
            out.append(v)
        return out
    assert edges["L0"][0]&1 and edges["R0"][0]&1
    if back:
        assert edges["L1"][0]&1 and edges["R1"][0]&1
        assert 0 in rel(BAD)[0]
        zl={0}
        zr={0}
        while True:
            nl=zl|{j for i in zl for j in range(L) if edges["L0"][i]>>j&1}
            nr=zr|{i for i in range(R) if any(edges["R0"][i]>>j&1 for j in zr)}
            if nl==zl and nr==zr:break
            zl,zr=nl,nr
        assert all(not (rel(INITIAL)[i]&zr) for i in zl)
    else:
        assert 0 in rel(INITIAL)[0] and all(not row for row in rel(BAD))
    for u,v,_ in RULES:
        if back:u,v=v,u
        a,b=rel(u),rel(v)
        assert all(x<=y for x,y in zip(a,b)),(u,v)
    return True

def solve(L,R,timeout,back=False):
    s=SolverFor("QF_BV")
    s.set(timeout=timeout*1000)
    dims={"L0":(L,L),"L1":(L,L),"R0":(R,R),"R1":(R,R),"B":(L,R),"D":(L,R)}
    edge={n:[BitVec(f"{n}_{i}",b) for i in range(a)] for n,(a,b) in dims.items()}
    def bit(x,i):return Extract(i,i,x)==BitVecVal(1,1)
    def mul(a,b,width):
        out=[]
        for x in a:
            y=BitVecVal(0,width)
            for i,z in enumerate(b):
                y=y|If(bit(x,i),z,BitVecVal(0,width))
            out.append(y)
        return out
    @lru_cache(None)
    def mat(w):
        if len(w)==1:return edge[w[0]]
        mid=(len(w)+1)//2
        a,b=mat(w[:mid]),mat(w[mid:])
        return mul(a,b,b[0].size())
    # Token names have one or two characters, so cache tuples, not strings.
    def code(w):
        side="L";out=[]
        for c in w:
            if c in "BD":
                assert side=="L"
                out.append(c);side="R"
            else:out.append(side+c)
        assert side=="R"
        return tuple(out)
    def m(w):return mat(code(w))
    s.add(bit(edge["L0"][0],0),bit(edge["R0"][0],0))
    if back:
        s.add(bit(edge["L1"][0],0),bit(edge["R1"][0],0))
        s.add(bit(m(BAD)[0],0))
        zl,zr=BitVec("zeroL",L),BitVec("zeroR",R)
        s.add(bit(zl,0),bit(zr,0))
        ini=m(INITIAL)
        for i in range(L):
            s.add(If(bit(zl,i),edge["L0"][i]&zl==edge["L0"][i],True))
            s.add(If(bit(zl,i),ini[i]&zr==0,True))
        for i in range(R):
            s.add(If(edge["R0"][i]&zr!=0,bit(zr,i),True))
    else:
        s.add(bit(m(INITIAL)[0],0))
        for x in m(BAD):s.add(x==0)
    for u,v,_ in RULES:
        if back:u,v=v,u
        for a,b in zip(m(u),m(v)):s.add(a&b==a)
    t=time.monotonic()
    status=s.check()
    elapsed=round(time.monotonic()-t,3)
    print("RESULT",L,R,"backward" if back else "forward",str(status),elapsed,flush=True)
    if status!=sat:return None
    model=s.model()
    edges={n:[model.eval(x,model_completion=True).as_long() for x in xs] for n,xs in edge.items()}
    assert independent_check(L,R,edges,back)
    cert=dict(table=TABLE,left=L,right=R,backward=back,edges=edges)
    print("HIT",json.dumps(cert,separators=(",",":")),flush=True)
    return cert

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--sizes",required=True)
    p.add_argument("--timeout",type=int,default=80)
    p.add_argument("--backward",action="store_true")
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    for pair in a.sizes.split(","):
        L,R=map(int,pair.split("x"))
        c=solve(L,R,a.timeout,a.backward)
        if c:
            a.output.write_text(json.dumps(c,indent=2)+"\n")
            break
