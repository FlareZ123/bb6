#!/usr/bin/env python3
"""Emit a blank-root F344 proof from compressed intervals, checked by Lean."""
import argparse,json,re
from pathlib import Path
from gen_finite_calls import Cert,ls
from gen_phase_prefixes import generate
from gen_anchor_gaps import header,cfg,unpack,chain,write,emit,trim
from anchor_verify_plan import packed,ones,SEED

def canon(s): return tuple(trim(list(s)))
def front(m,n,var):
    return f"frontB {n-1} {var}" if m else f"ent B 6 (sixes {n-1} ++ false::{var}) []"

def macro(i,r,out):
    name=f"AnchorMacro{i:03d}";ns="BB6.Agent50F344Finite."+name
    m,n,h=r["mode"],r["n"],r["head"];top=h+m
    start=unpack(packed(1,h,ones(top,"330"*m+"6"*n+r["initial"])))
    if r["kind"]=="full":
        end=unpack(packed(1,h+4,ones(top+4,"330"*m+"6"*(n+1)+r["final"])))
    else:
        q=r["q"];h2=top-4*r["block"]-q%4
        end=unpack(packed(q//4,h2,ones(top,r["controller"]+r["final"])))
    c=Cert();s=tuple(int(x,16) for x in r["initial"])+(0,)*8
    t,p=c.safe_path(r["calls"],s)
    assert canon(t)==canon(int(x,16) for x in r["final"]),i
    lines=header(["AnchorPadding"],ns)+c.lines
    lines += [f"def initialBits : List Bool := tailBits {ls(s)} []",
              f"def finalBits : List Bool := tailBits {ls(t)} []",
              f"def macroInput : Z0 := {front(m,n,'initialBits')}"]
    if r["kind"]=="full":
        goal=front(m,n+1,"finalBits")
        proof=f"finite_frontier{'B' if m else 'A'} {n-1} initialBits finalBits ({p} [])"
    else:
        pre,goal,nn,_,d=generate(m,n,r["calls"]+1,i,True)
        assert nn==n and d["q"]==r["q"] and d["i"]==r["block"],i
        lines.append(pre)
        goal=re.sub(r"\bt\b","finalBits",goal)
        proof=f"phase{i}_prefix initialBits finalBits ({p} [])"
    lines += [f"def macroOutput : Z0 := {goal}",
              f"theorem raw : Exec macroInput macroOutput := {proof}",
              f"def input : Z0 := {cfg(start)}",
              f"def output : Z0 := {cfg(end)}",
              "theorem reached : EqExec input output :=",
              "  eqExec_padding (zeq_of_pad_eq macroInput input rfl (by decide) (by decide))",
              "    (zeq_of_pad_eq macroOutput output rfl (by decide) (by decide)) (exec_eq raw)",
              "#print axioms reached"]
    write(out,name,ns,lines)
    return start,end

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("plan",type=Path);ap.add_argument("gaps",type=Path);ap.add_argument("out",type=Path)
    a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    plan=json.loads(a.plan.read_text());gaps=json.loads(a.gaps.read_text())
    intervals=[]
    for i,r in enumerate(plan["macros"]):
        z,w=macro(i,r,a.out)
        intervals.append((r["start"],r["end"],f"AnchorMacro{i:03d}",z,w))
    for i,g in enumerate(gaps):
        emit(g,i,256,16,a.out)
        intervals.append((g["start"],g["end"],f"AnchorGap{i:03d}",unpack(g["before"]),unpack(g["after"])))
    intervals.sort()
    assert intervals[0][0]==0 and intervals[-1][1]==plan["limit"]
    for x,y in zip(intervals,intervals[1:]):
        assert x[1]==y[0] and x[4]==y[3],(x[:3],y[:3])
    names=[x[2] for x in intervals]
    ns="BB6.Agent50F344Finite"
    lines=header(names,ns)+[
        f"def compressedAnchorSuffix : List Bool := (bits {ls(tuple(int(x,16) for x in SEED))}).tail ++ List.replicate 4 false",
        "def compressedTarget : Z0 := ent B 6 (sixes 9 ++ false::compressedAnchorSuffix) []",
        f"theorem compressedRaw : EqExec {names[0]}.input {names[-1]}.output :=",
        "  "+chain([x+".reached" for x in names],"eqExec_compose"),
        "theorem compressed_anchor_entry : EqExec ⟨0,[],[]⟩ compressedTarget :=",
        f"  eqExec_padding (zeq_of_pad_eq {names[0]}.input ⟨0,[],[]⟩ rfl (by decide) (by decide))",
        f"    (zeq_of_pad_eq {names[-1]}.output compressedTarget rfl (by decide) (by decide)) compressedRaw",
        "#print axioms compressed_anchor_entry"]
    write(a.out,"CompressedAnchorEndpoint",ns,lines)
    print(f"Generated {len(plan['macros'])} macro certificates, {len(gaps)} direct gaps and composed root.")
if __name__=="__main__":main()
