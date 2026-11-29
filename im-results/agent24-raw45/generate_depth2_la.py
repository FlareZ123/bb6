#!/usr/bin/env python3
"""Complete Raw45 B1=0LA/A1=1LC using source-checked sweeps and reflected FAR."""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as extended
import sweep_synth as synth

PARENTS = {"la1c": "1RB1LC_1RC0LA_0RD---_1LD1RB_------_------"}
MACHINES = [
"1RB1LC_1RC0LA_0RD1LE_1LD1RB_1LC0LF_---1RC",
"1RB1LC_1RC0LA_0RD1LE_1LD1RB_0LF---_0LA1LF",
"1RB1LC_1RC0LA_0RD1LE_1LD1RB_0RB0LF_---1LE",
"1RB1LC_1RC0LA_0RD1LF_1LD1RB_0LA1LE_0LE---",
"1RB1LC_1RC0LA_0RD1LF_1LD1RB_---1LF_0RB0LE",
"1RB1LC_1RC0LA_0RD1LF_1LD1RB_---1RC_1LC0LE",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_---0RF_0LC0LA",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_---0RF_1LD0LA",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_1RF1LB_---1RB",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_---0RF_1LF0LA",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_1RD1LF_---0LE",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_---1RF_1LB0LD",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_---1RF_1LB1RC",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_0LC0LA_---0RE",
"1RB1LC_1RC0LA_0RD1RE_1LD1RB_1RC1LF_---0LE",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_1LD0LA_---0RE",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_1LE0LA_---0RE",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_---1RB_1RE1LB",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_---0LF_1RD1LE",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_1LB0LD_---1RE",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_1LB1RC_---1RE",
"1RB1LC_1RC0LA_0RD1RF_1LD1RB_---0LF_1RC1LE",
]
FARS = [
("1RB1LC_1RC0LA_0RD1LE_1LD1RB_1LA0LF_---0LA",
 [1025,288,512,512,64,4096,256,32,1089,512,64,4096,4096],
 [256,1,1024,1025,32,1,256,1,1024,256,32,1,4096],6306),
("1RB1LC_1RC0LA_0RD1LF_1LD1RB_---0LA_1LA0LE",
 [2049,272,512,512,4096,64,256,16,2113,512,4096,64,4096],
 [256,1,2048,2049,1,16,256,1,2048,256,1,16,4096],5266),
]

def emit_far(m, mod, r0, r1, z):
    ns = "BB6.Agent24" + mod
    raw=m.replace("_","")
    code=[24 if raw[i]=="-" else 4*(ord(raw[i+2])-65)+2*int(raw[i])+int(raw[i+1]=="R") for i in range(0,36,3)]
    return f"""import FastFAR
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6Coverage.FAR
def table : PartialMachine := FAR.fromCodes {code}
def cert : Data 2 := ⟨0,[0,1,0,1],{r0},{r1},{z}⟩
theorem checked : cert.fastValid (reflectPartial table) = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  reflectNever m (cert.sound (reflectPartial table) (cert.fastValid_sound (reflectPartial table) checked) (reflectTable m) (reflectCompatible table m hm))
#print axioms never
end {ns}
"""

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("key",choices=PARENTS)
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    prefix="Raw45D2Auto"+args.key.upper()
    for i,m in enumerate(MACHINES):
        mod=f"{prefix}Growth{i:02d}"
        p=base.parse(m)
        proof=synth.discover(p,4000,250) or synth.discover(p,4000,250,multi=True)
        if not proof: raise RuntimeError(f"No symbolic recurrence: {m}")
        entry,fam,steps,a,b=proof
        # Bound definitional reductions by splitting long literal packets.
        short=[]
        for s in steps:
            if isinstance(s,synth.Finite):
                start=s.start
                left=s.k
                while left:
                    k=min(left,5)
                    end=start
                    for _ in range(k): end=synth.step(p,end)
                    short.append(synth.Finite(start,end,k))
                    start=end
                    left-=k
                assert start==s.end
            else: short.append(s)
        (out/(mod+".lean")).write_text(synth.emit(p,mod,(entry,fam,short,a,b)),encoding="utf-8")
        extended.EXTERNAL[m]=mod
    for i,(m,r0,r1,z) in enumerate(FARS):
        mod=f"{prefix}Far{i}"
        (out/(mod+".lean")).write_text(emit_far(m,mod,r0,r1,z),encoding="utf-8")
        extended.EXTERNAL[m]=mod
    base.PARENTS=PARENTS
    base.BOUND=extended.BOUND
    base.audit=extended.audit
    base.emit_tree=extended.emit_tree
    base.emit_child=extended.emit_child
    base.emit_parent(out,args.key)

if __name__=="__main__":
    main()
