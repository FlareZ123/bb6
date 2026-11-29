#!/usr/bin/env python3
"""Emit bounded exact zipper computations for the compressed anchor gaps."""
import argparse,json
from pathlib import Path
TABLE="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF"
def header(imports,ns):
    return ["import "+x for x in imports]+[
      "set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace "+ns,
      "open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50F344Finite"]
def bits(s):
    return "["+",".join("true" if x else "false" for x in s)+"]"
def cfg(z):
    q,l,r=z
    return f"⟨{q},{bits(l)},{bits(r)}⟩"
def unpack(a):
    q,h,lo,w=a["q"],a["h"],a["lo"],a["bits"]
    z=h-lo
    assert 0<=z<len(w)
    return q,[int(x) for x in w[:z+1][::-1]],[int(x) for x in w[z+1:]]
def trim(s):
    s=s[:]
    while s and not s[-1]:s.pop()
    return s
def step(z):
    q,l,r=z
    w,d,p=TABLE[6*q+3*(l[0] if l else 0):][:3]
    assert w!='-'
    return (ord(p)-65,
            ([r[0] if r else 0,int(w)]+l[1:]) if d=='R' else l[1:],
            r[1:] if d=='R' else [int(w)]+r)
def chain(names,join="compose"):
    if len(names)==1:return names[0]
    mid=len(names)//2
    return f"({join} {chain(names[:mid],join)} {chain(names[mid:],join)})"
def write(out,name,ns,lines):
    (out/(name+".lean")).write_text("\n".join(lines+["end "+ns])+"\n")
def emit(g,i,chunk,shard,out):
    start=unpack(g["before"]);end=unpack(g["after"])
    z=start;N=g["end"]-g["start"];assert N>0
    module=f"AnchorGap{i:03d}";ns="BB6.Agent50F344Finite."+module
    parts=[];reaches=[]
    for a in range(0,N,chunk*shard):
        name=module+f"Part{len(parts):03d}";pns=ns+f".Part{len(parts):03d}"
        lines=header(["AnchorPadding"],pns)+[f"def z0 : Z0 := {cfg(z)}"]
        names=[]
        for j,k in enumerate(range(a,min(a+chunk*shard,N),chunk)):
            cost=min(chunk,N-k)
            for _ in range(cost):z=step(z)
            lines.append(f"def z{j+1} : Z0 := {cfg(z)}")
            nm=f"part{j}"
            lines.append(f"theorem {nm} : Exec z{j} z{j+1} := ⟨{cost},by decide,rfl⟩")
            names.append(nm)
        lines.extend([f"def output : Z0 := z{len(names)}",
            f"theorem reached : Exec z0 output := {chain(names)}"])
        write(out,name,pns,lines);parts.append(name);reaches.append(pns+".reached")
    assert z[0]==end[0] and trim(z[1])==trim(end[1]) and trim(z[2])==trim(end[2]),g
    lines=header(parts,ns)+[f"def input : Z0 := {cfg(start)}",
        f"def output : Z0 := {cfg(end)}",
        f"def rawOutput : Z0 := Part{len(parts)-1:03d}.output",
        f"theorem raw : Exec input rawOutput := {chain(reaches)}",
        "theorem reached : EqExec input output :=",
        "  eqExec_padding (zeq_refl input) (zeq_of_pad_eq rawOutput output rfl (by decide) (by decide)) (exec_eq raw)",
        "#print axioms reached"]
    write(out,module,ns,lines)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("gaps",type=Path);ap.add_argument("out",type=Path)
    ap.add_argument("--chunk",type=int,default=256);ap.add_argument("--shard",type=int,default=16)
    ap.add_argument("--index",type=int)
    a=ap.parse_args();assert a.chunk>0 and a.shard>0
    a.out.mkdir(parents=True,exist_ok=True)
    gs=json.loads(a.gaps.read_text())
    for i,g in enumerate(gs):
        if a.index is not None and a.index!=i:continue
        emit(g,i,a.chunk,a.shard,a.out)
if __name__=="__main__":main()
