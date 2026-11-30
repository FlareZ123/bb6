#!/usr/bin/env python3
"""Generate independently compilable H272 reset-interval certificate shards."""
from generate_reset import generate, rle, balanced, struct
from pathlib import Path
import argparse
import json
import re

def emit_parallel(entries,uses,points,name,out,shard=100,batch=100):
    out=Path(out)
    out.mkdir(parents=True,exist_ok=True)
    def header(f,imports):
        for mod in imports:
            f.write("import "+mod+"\n")
        f.write(f"namespace {name}\nopen H272Region\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    sweeps=[i for i,(r,op,c) in enumerate(entries) if op[0]=="sweep"]
    mods=[]
    owners={}
    for k in range(0,len(sweeps),shard):
        mod=name+f"Table{k//shard}"
        with (out/(mod+".lean")).open("w") as f:
            header(f,["H272ResetPhase"])
            for i in sweeps[k:k+shard]:
                owners[i]=mod
                r,op,c=entries[i]
                f.write(f"def s{i} : ResetSummary := {struct(r)}\n")
                f.write(f"theorem good{i} : s{i}.Sound := sweep_sound (w := {rle(op[1])}) (by decide +kernel)\n")
            f.write(f"#print axioms good{i}\nend {name}\n")
        mods.append(mod)
    def flatten(i):
        r,op,c=entries[i]
        if op[0]=="sweep":return [i]
        if op[0]=="seq":return flatten(op[1])+flatten(op[2])
        raise ValueError("expected flat phase sequence")
    parts=[]
    for k in range(0,len(uses),batch):
        part=name+f"Part{k//batch}"
        parts.append(part)
        deps=sorted({owners[j] for i,n in uses[k:k+batch] for j in flatten(i)})
        with (out/(part+".lean")).open("w") as f:
            header(f,deps)
            names=[]
            for i in range(k,min(k+batch,len(uses))):
                idx,n=uses[i]
                a,s=points[i];b,t=points[i+1]
                ids=flatten(idx)
                r,_,_=entries[idx]
                proof="all_nil"
                for j in reversed(ids):proof=f"(all_cons good{j} {proof})"
                f.write(f"theorem step{i} : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := phase_use_sound (r := {struct(r)}) (n := {n}) {proof} (by decide +kernel) (by decide +kernel)\n")
                names.append(f"step{i}")
            a,s=points[k];b,t=points[k+len(names)]
            f.write(f"theorem path{k//batch} : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := {balanced(names)}\n#print axioms path{k//batch}\nend {name}\n")
    with (out/(name+".lean")).open("w") as f:
        header(f,parts)
        a,s=points[0];b,t=points[-1]
        f.write(f"theorem checkedPath : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := {balanced([f'path{i}' for i in range(len(parts))])}\n#print axioms checkedPath\nend {name}\n")
    return mods,parts,name

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("a",type=int)
    p.add_argument("b",type=int)
    p.add_argument("target",type=int)
    p.add_argument("blocks",type=int)
    p.add_argument("name")
    p.add_argument("out")
    p.add_argument("--look",type=int,default=12)
    p.add_argument("--shard",type=int,default=100)
    p.add_argument("--batch",type=int,default=100)
    a=p.parse_args()
    e,u,pts,stats=generate(a.a,a.a+a.b,a.target,a.blocks,a.look)
    print(json.dumps(stats))
    if u:
        mods,parts,name=emit_parallel(e,u,pts,a.name,a.out,a.shard,a.batch)
        print(json.dumps(dict(tables=mods,parts=parts,final=name)))
