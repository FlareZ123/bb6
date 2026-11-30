#!/usr/bin/env python3
"""Exact source generator for B1=1RA sibling parents.

Reuse the saved affine families; only replay their symbolic packets, not
the earlier discovery search. All coverage is checked by the original
Lean kernel. Hard-leaf modules provide separate inductive certificates.
"""
import argparse,json
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as ext
import sweep_synth as synth
from generate_depth2_ra import short_packets

HERE=Path(__file__).parent
PARENTS={"r1a0re":"1RB0RE_1RC1RA_0RD---_1LD1RB_------_------",
         "r1a0lc":"1RB0LC_1RC1RA_0RD---_1LD1RB_------_------",
         "r1a1lc":"1RB1LC_1RC1RA_0RD---_1LD1RB_------_------",
         "r1a1re":"1RB1RE_1RC1RA_0RD---_1LD1RB_------_------"}
HARD={
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_0LC---_0RA1LC":("Raw45D2R1A1REDefect","zero"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_0LC---_1LA1LC":("Raw45D2R1A1REDoubling","zero"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LC---_0RA0LA":("Raw45D2R1A1REMarker","ra"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LC---_0RE0LA":("Raw45D2R1A1REMarker","re"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LC---_0RA1LC":("Raw45D2R1A1REDefect","ra"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LC---_0RE1LC":("Raw45D2R1A1REDefect","re"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LC---_1LA1LC":("Raw45D2R1A1REDoubling","one"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LC---_1LE1LC":("Raw45D2R1A1REMarkedDouble","le"),
"1RB1RE_1RC1RA_0RD0RF_1LD1RB_1LC0LF_---1LE":("Raw45D2R1A1REConversion","rf"),
"1RB1RE_1RC1RA_0RD1LC_1LD1RB_1LC0LF_---1LE":("Raw45D2R1A1REConversion","lc"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LE0LF_0RA1LF":("Raw45D2R1A1RETernary","ra"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LE0LF_0RB1LF":("Raw45D2R1A1RETernary","rb"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LE0LF_0RD1LF":("Raw45D2R1A1RETernary","rd"),
"1RB1RE_1RC1RA_0RD0RC_1LD1RB_1LF0RF_---0LA":("Raw45D2R1A1REDouble","p"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF0LB_0RA0LF":("Raw45D2R1A1RECounter","lb0"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF0LD_0RA0LF":("Raw45D2R1A1RECounter","ld0"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF0RD_0RA0LF":("Raw45D2R1A1RECounter","rd0"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1LD_0RA0LF":("Raw45D2R1A1RECounter","ld1"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1RA_0RA0LF":("Raw45D2R1A1RECounter","ra1"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1RB_0RA0LF":("Raw45D2R1A1RECounter","rb1"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1RC_0RA0LF":("Raw45D2R1A1RECounter","rc1"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1RD_0RA0LF":("Raw45D2R1A1RECounter","rd1"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1LD_0RB0LF":("Raw45D2R1A1REResidue","ld"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1RA_0RB0LF":("Raw45D2R1A1REResidue","ra"),
"1RB1RE_1RC1RA_0RD---_1LD1RB_1LF1RB_0RE0LF":("Raw45D2R1A1RECounter","er"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LF---_0LA1LC":("Raw45D2R1A1REMarkedDouble","lf"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LF---_0RA1LC":("Raw45D2R1A1REAlternate","p"),
"1RB1RE_1RC1RA_0RD0LF_1LD1RB_1LF---_1LA1LC":("Raw45D2R1A1REDoubling","lf"),
"1RB1LC_1RC1RA_0RD0LE_1LD1RB_0LF1LE_0RC---":("Raw45D2R1A1LCTernary",None),
"1RB1LC_1RC1RA_0RD0RE_1LD1RB_---0RF_0RC0LD":("Raw45D2R1A1LCThreeCell",None),
"1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RA1LF":("Raw45D2R1A1LCCounter","ra"),
"1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RB1LF":("Raw45D2R1A1LCCounter","rb"),
"1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RD1LF":("Raw45D2R1A1LCCounter","rd"),
"1RB0LC_1RC1RA_0RD0LE_1LD1RB_1LF0RE_1LC---":("Raw45D2R1A0LCPair","defect"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_0LB---":("Raw45D2R1A0LCPair","lb0"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_0RA---":("Raw45D2R1A0LCPair","ra0"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_0RB---":("Raw45D2R1A0LCPair","rb0"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_0RC---":("Raw45D2R1A0LCPair","rc0"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_1LA---":("Raw45D2R1A0LCPair","la1z"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_1LB---":("Raw45D2R1A0LCPair","lb1z"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LC_1RD---":("Raw45D2R1A0LCPair","rd1z"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_0RD---":("Raw45D2R1A0LCPair","rd0"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_0RE---":("Raw45D2R1A0LCPair","re0"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_1LA---":("Raw45D2R1A0LCPair","la1"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_1LB---":("Raw45D2R1A0LCPair","lb1"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_1LC---":("Raw45D2R1A0LCPair","lc1"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_1RB---":("Raw45D2R1A0LCPair","rb1"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_1LF1LC_1RC---":("Raw45D2R1A0LCPair","rc1"),
"1RB0LC_1RC1RA_0RD1LE_1LD1RB_0LF1LE_0RC---":("Raw45D2R1A0LCSweep","eSweep"),
"1RB0LC_1RC1RA_0RD1RE_1LD1RB_0LF---_0RB1LF":("Raw45D2R1A0LCSweep","fBase1"),
"1RB0LC_1RC1RA_0RD1RE_1LD1RB_0LF---_0RD1LF":("Raw45D2R1A0LCSweep","fSweep"),
"1RB0RE_1RC1RA_0RD---_1LD1RB_0LF1LE_0RC1LE":("Raw45D2R1A0RECounter","ec"),
"1RB0RE_1RC1RA_0RD---_1LD1RB_0RD1LF_0LE1LE":("Raw45D2R1A0RECounter","ed"),
"1RB0RE_1RC1RA_0RD1LC_1LD1RB_0RF1LF_0LC---":("Raw45D2R1A0RECounter","fc"),
"1RB0RE_1RC1RA_0RD0LE_1LD1RB_1LF1LC_1LC---":("Raw45D2R1A0REDefect",None),
"1RB0RE_1RC1RA_0RD0RC_1LD1RB_1LF0LA_1LE---":("Raw45D2R1A0REThreefold",None),
}

def swap(s):
    rows=s.translate(str.maketrans("EF","FE")).split("_")
    rows[4],rows[5]=rows[5],rows[4]
    return "_".join(rows)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("key",choices=PARENTS)
    ap.add_argument("out",type=Path)
    args=ap.parse_args();out=args.out;out.mkdir(parents=True,exist_ok=True)
    parent=PARENTS[args.key];tag=parent[3:6];prefix="Raw45D2Auto"+args.key.upper()
    if args.key=="r1a1re":
        data=json.loads((HERE/"raw45-r1a1re-discovery.json").read_text())
        data["failed"]=data["hard"]
    else:data=json.loads((HERE/"Raw45R1A-sibling-discovery.json").read_text())[tag]
    graftmod=prefix+"Grafts";imports=[];decls=[]
    def literal(name,machine,t,h):
        # Freeze the receiving discovery literal independently of the producer.
        # The kernel must prove equality of all twelve slots before grafting.
        decls.extend([base.table(name,base.parse(machine)),
            f"theorem {name}_literal : {name} = {t} := by\n"
            "  funext s\n  rcases s with ⟨q,b⟩\n"
            "  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n"
            "  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide",
            f"theorem {name}_never : ∀ m, compatible {name} m → NeverHalts m := by\n"
            f"  rw [{name}_literal]\n  exact {h}"])
    def register(i,machine,t,h):
        name=f"g{i:03d}"
        literal(name,machine,t,h)
        ext.EXTERNAL[machine]=f"{graftmod}:{name}:{name}_never"
        # For LC parent only: its E/F conjugate also lies in same parent.
        if swap(parent)==parent and swap(machine)!=machine:
            if "Raw45LBSwapNever" not in imports:imports.append("Raw45LBSwapNever")
            literal(name+"s",swap(machine),
                f"BB6.Agent24Raw45SwapWeighted.swapPartial {name}",
                f"BB6.Agent24Raw45LBSwapNever.swapNever {name}_never")
            ext.EXTERNAL[swap(machine)]=f"{graftmod}:{name}s:{name}s_never"
    for i,record in enumerate(data["solved"]):
        s=record["s"];p=base.parse(s)
        q,l,r=record["family"];family=(q,tuple(tuple(x) for x in l),tuple(tuple(x) for x in r))
        trace=synth.trace_symbolic(p,family)
        if trace is None:raise RuntimeError("saved family no longer traces: "+s)
        steps,a,b=trace
        assert (a,b)==(record["a"],record["b"]),(s,a,b,record["a"],record["b"])
        result=(record["entry"],family,steps,a,b)
        mod=f"{prefix}Growth{i:03d}";ns="BB6.Agent24"+mod
        (out/(mod+".lean")).write_text(synth.emit(p,mod,short_packets(p,result)),encoding="utf-8")
        imports.append(mod);register(i,s,ns+".table",ns+".never")
    for i,s in enumerate(data["failed"],len(data["solved"])):
        if s not in HARD:raise RuntimeError("unresolved hard leaf "+s)
        mod,v=HARD[s];ns="BB6.Agent24"+mod
        if mod not in imports:imports.append(mod)
        arg="" if v is None or v=="p" else " ."+v
        register(i,s,ns+(".p" if v=="p" else ".table")+arg,ns+".never"+arg)
    (out/(graftmod+".lean")).write_text("\n".join([*(f"import {m}" for m in imports),
        "open BB6Coverage","namespace BB6.Agent24"+graftmod,*decls,
        "end BB6.Agent24"+graftmod,""]),encoding="utf-8")
    old=ext.emit_tree
    def emit(t,bank):
        if t[0]=="external" and t[1].startswith(graftmod+":"):
            mod,table,proof=t[1].split(":");ns="BB6.Agent24"+mod
            return f".proven {ns}.{table} {ns}.{proof}"
        return old(t,bank)
    def child(out,prefix,i,p,t):
        mod,ns=ext.emit_child(out,prefix,i,p,t);path=out/(mod+".lean")
        txt=path.read_text(encoding="utf-8")
        if f"BB6.Agent24{graftmod}." in txt:path.write_text(f"import {graftmod}\n"+txt,encoding="utf-8")
        return mod,ns
    base.PARENTS=PARENTS;base.BOUND=ext.BOUND
    base.audit=ext.audit;base.emit_tree=emit;base.emit_child=child
    base.emit_parent(out,args.key)

if __name__=="__main__":main()
