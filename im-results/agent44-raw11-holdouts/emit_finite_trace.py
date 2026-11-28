"""Reproduce segmented finite-hole proofs in the original packed simulator."""
import json
from pathlib import Path
import sys

HEADER = """set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
"""

def bit(x):
    return str(bool(x)).lower()

def join(spans, lines):
    while len(spans) > 1:
        out = []
        for i in range(0, len(spans), 2):
            a, b = spans[i]
            if i+1 == len(spans):
                out.append((a,b))
                continue
            c,d = spans[i+1]
            assert b == c
            lines.append(f"theorem span{a}_{d} : runP table {d-a} z{a} = some z{d} := @joinP table {b-a} {d-c} z{a} z{b} z{d} span{a}_{b} span{c}_{d}")
            out.append((a,d))
        spans = out
    return spans[0]

def emit(record, out):
    module,ns=record["module"],record["namespace"]
    stem=ns.replace("BB6.","").replace(".","")
    n,slot=record["witness"]["steps"],record["witness"]["slot"]
    assert record["bound"] == n+6
    text=record["table"].replace("_","")
    ss=[text[i:i+3] for i in range(0,36,3)]
    assert len(text)==36 and ss.count("---")==1 and ss[slot]=="---"
    tr=[None if t=="---" else (int(t[0]),t[1]=="R",ord(t[2])-65) for t in ss]
    def write(name, imports, lines):
        body=["import "+x for x in imports]+[HEADER,"namespace "+ns]+lines+["end "+ns]
        (out/(name+".lean")).write_text("\n".join(body)+"\n")
    data=["def table : PartialMachine := fun s => match s.1.val,s.2 with"]
    for j,x in enumerate(tr):
        if x is not None:
            w,d,q=x
            data.append(f"  | {j//2},{bit(j%2)} => some (some ⟨{bit(w)},{bit(d)},{q}⟩)")
    data+=["  | _,_ => none","def z0 : P := startP"]
    q=l=r=0
    pts=[0]
    for j in range(1,n+1):
        w,d,q=tr[2*q+(l&1)]
        if d:
            l,r=(r&1)+2*w+4*(l//2),r//2
        else:
            l,r=l//2,w+2*r
        if j%4096==0 or j==n:
            data.append(f"def z{j} : P := ⟨{q},{l},{r}⟩")
            pts.append(j)
    assert 2*q+(l&1)==slot
    write(stem+"Data",["FastPhaseTree"],data)
    spans=list(zip(pts,pts[1:]))
    group_size=4 if n>100000 else 1
    groups=[]
    for i in range(0,len(spans),group_size):
        group=spans[i:i+group_size]
        lines=[f"theorem span{a}_{b} : runP table {b-a} z{a} = some z{b} := by decide +kernel" for a,b in group]
        a,b=join(group,lines)
        name=stem+f"Part{i//group_size:02}"
        write(name,[stem+"Data"],lines)
        groups.append((name,a,b))
    top=[]
    join([(a,b) for _,a,b in groups],top)
    top += [f"theorem safe : ∀ m, compatible table m → WeightedBound {n+6} m :=",
            f"  lastPacked {n+6} table {n} ({slot//2},{bit(slot%2)}) z{n} span0_{n} (by decide) (by decide) (by decide) (by decide) (by decide)",
            f"theorem cover : Cover (WeightedBound {n+6}) table := .leaf _ safe",
            "#print axioms cover"]
    write(stem,[name for name,_,_ in groups],top)
    return stem

if __name__=="__main__":
    sys.set_int_max_str_digits(0)
    parent,out=int(sys.argv[1]),Path(sys.argv[2])
    out.mkdir(parents=True,exist_ok=True)
    reg=json.loads(Path(__file__).with_name("exact-leaf-cuts.json").read_text())
    rows=[x for x in reg if x["id"]==parent and x.get("prepare")=="finite-trace"]
    assert rows
    roots=[emit(x,out) for x in rows]
    module=rows[0]["module"]
    assert all(x["module"]==module for x in rows)
    if roots!=[module]:
        (out/(module+".lean")).write_text("".join("import "+r+"\n" for r in roots))
