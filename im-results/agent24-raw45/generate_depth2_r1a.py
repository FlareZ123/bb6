#!/usr/bin/env python3
"""Raw45 B1=1RA/A1=0RC: eight affine and four counter witnesses,
their exact E/F conjugates, and the late last-hole pair.
Discovery is untrusted; emitted Lean certifies the literal full tree.
"""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as ext
import sweep_synth as synth
from generate_depth2_ra import short_packets

PARENT="1RB0RC_1RC1RA_0RD---_1LD1RB_------_------"
AFFINE=[
    "1RB0RC_1RC1RA_0RD0LE_1LD1RB_1LF---_0RF1LA",
    "1RB0RC_1RC1RA_0RD0LE_1LD1RB_1LF---_1LC1LA",
    "1RB0RC_1RC1RA_0RD0LE_1LD1RB_1LF---_1RB1LA",
    "1RB0RC_1RC1RA_0RD0RE_1LD1RB_0RC0RF_---0RC",
    "1RB0RC_1RC1RA_0RD0RE_1LD1RB_0RC0RF_---0RE",
    "1RB0RC_1RC1RA_0RD0RE_1LD1RB_0RC0RF_---1LE",
    "1RB0RC_1RC1RA_0RD0RE_1LD1RB_0RC1RF_---0LC",
    "1RB0RC_1RC1RA_0RD0RE_1LD1RB_0RC1RF_---1LA",
]
COUNTERS={
    "1RB0RC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_---1LE":"alt",
    "1RB0RC_1RC1RA_0RD1LE_1LD1RB_0LF---_0RA1LF":"ra",
    "1RB0RC_1RC1RA_0RD1LE_1LD1RB_0LF---_0RC1LF":"rc",
    "1RB0RC_1RC1RA_0RD1LE_1LD1RB_0LF---_0RD1LF":"rd",
}
LATE="1RB0RC_1RC1RA_0RD1LE_1LD1RB_1LF---_1RB0LF"
COUNTER_MOD="Raw45D2R1A0RCCounter"
GRAFT="Raw45D2R1A0RCGrafts"

def swap(s):
    rows=s.translate(str.maketrans("EF","FE")).split("_")
    rows[4],rows[5]=rows[5],rows[4]
    return "_".join(rows)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("key",choices=["r1a0rc"])
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    out=args.out;out.mkdir(parents=True,exist_ok=True)
    imports=[COUNTER_MOD,"Raw45LBSwapNever"]
    decls=[]
    def graft(i,machine,table,proof):
        for j,s in enumerate([machine,swap(machine)]):
            name=f"g{i:02d}_{j}"
            t=table if j==0 else f"BB6.Agent24Raw45SwapWeighted.swapPartial ({table})"
            h=proof if j==0 else f"BB6.Agent24Raw45LBSwapNever.swapNever ({proof})"
            decls.extend([f"def {name} : PartialMachine := {t}",
                f"theorem {name}_never : ∀ m, compatible {name} m → NeverHalts m := {h}"])
            ext.EXTERNAL[s]=f"{GRAFT}:{name}:{name}_never"
    for i,machine in enumerate(AFFINE):
        p=base.parse(machine)
        result=synth.discover(p,4000,250) or synth.discover(p,4000,250,multi=True)
        if result is None:raise RuntimeError("unresolved affine recurrence: "+machine)
        mod=f"Raw45D2AutoR1A0RCGrowth{i:02d}"
        (out/(mod+".lean")).write_text(synth.emit(p,mod,short_packets(p,result)),encoding="utf-8")
        imports.append(mod)
        ns="BB6.Agent24"+mod
        graft(i,machine,ns+".table",ns+".never")
        print(f"{mod}: entry={result[0]}, cost={result[3]}n+{result[4]}",flush=True)
    ns="BB6.Agent24"+COUNTER_MOD
    for i,(machine,v) in enumerate(COUNTERS.items(),len(AFFINE)):
        graft(i,machine,f"{ns}.table .{v}",f"{ns}.never .{v}")
    (out/(GRAFT+".lean")).write_text(
        "\n".join([*(f"import {m}" for m in imports),"open BB6Coverage",
            "namespace BB6.Agent24"+GRAFT,*decls,"end BB6.Agent24"+GRAFT,""]),encoding="utf-8")
    # Exact last-hole queries; ordinary audit will certify them.
    for m in (LATE,swap(LATE)):
        p=base.parse(m)
        assert p.count(-1)==1 and ext.scan_fast(p,9994,64)[0:2]==("query",8966)
    # Grafts have distinct declarations, not table functions of a parameter.
    original=ext.emit_tree
    def emit(t,bank):
        if t[0]=="external" and t[1].startswith(GRAFT+":"):
            mod,table,proof=t[1].split(":")
            ns="BB6.Agent24"+mod
            return f".proven {ns}.{table} {ns}.{proof}"
        return original(t,bank)
    def child(out,prefix,i,p,t):
        mod,ns=ext.emit_child(out,prefix,i,p,t)
        path=out/(mod+".lean")
        txt=path.read_text(encoding="utf-8")
        if f"BB6.Agent24{GRAFT}." in txt:
            path.write_text(f"import {GRAFT}\n"+txt,encoding="utf-8")
        return mod,ns
    base.PARENTS={args.key:PARENT};base.BOUND=ext.BOUND
    base.audit=ext.audit;base.emit_tree=emit;base.emit_child=child
    base.emit_parent(out,args.key)

if __name__=="__main__":main()
