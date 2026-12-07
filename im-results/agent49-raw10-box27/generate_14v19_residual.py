#!/usr/bin/env python3
"""Proof-producing reduction of D14/D19 to exact one-halt literals.

Reuse the completed probe and its synthesized proofs. Retry only shift-register
widths whose previous run rejected a successful closure for its dimensions.
For the remaining rows try a new stack abstraction: suffix bits plus a modular
polynomial fingerprint of the entire stack. All automata are checked in Lean.
Unresolved rows become *explicit hypotheses*, never sentinel proofs.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
from pathlib import Path

import dynamic_sweep_bank as dynamic
import generate_orbit_child as orbit
from generate_slice import cert
from generate_14v19_far import unique_file, install_bank
from compact_join import compact

PREFIX = "Box27Orbit14V19"
NS = "BB6.Agent49." + PREFIX
RB = NS + "ResidualBank"
RES = "BB6.Agent49.Box27Residual"
LIMIT = 100_000
COUNTER_MODULE = "Box27D14V19Counter"
# Exact literal identity, not merely the position in an artifact roster.
COUNTER_ROWS = {
    (8,22,11,4,13,13,14,19,8,9,3,-1): "r05",
    (8,22,11,4,13,13,14,19,8,9,15,-1): "r06",
    (8,22,11,4,13,13,14,19,8,9,19,-1): "r07",
    (8,24,11,1,13,13,14,19,8,9,4,-1): "r10",
    (8,24,11,1,13,13,14,19,21,9,4,-1): "r11",
    (8,24,11,4,13,13,14,19,8,9,4,-1): "r14",
    (8,24,11,4,13,13,14,19,21,9,4,-1): "r16",
}


def modword(k, m, base):
    mask = (1 << k) - 1
    return (0, 0), lambda x, b: (((x[0] << 1) | b) & mask,
                                  (base * x[1] + b) % m)


def literal(row):
    return "BB6.Agent49.Box27LiteralBank.literalRow [" + ", ".join(
        "none" if x < 0 else f"some {x}" for x in row) + "]"


def emit_far(out, module, row, c):
    src = f"""import Box27LiteralBank
import TwoSidedAutomata
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.{module}
open BB6Coverage
def table : PartialMachine := {literal(row)}
def cert : BB6.Agent4Automata.Cert := {cert(c)}
theorem checked : BB6.Agent4Automata.check table cert = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent4Automata.never table cert checked m hm
#print axioms checked
#print axioms never
end BB6.Agent49.{module}
"""
    (out / (module + ".lean")).write_text(src)


def emit_residual_bank(out, rows):
    s = f"""import {PREFIX}Bank
import Box27Residual
import Box27CanonicalFrontier
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {RB}
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49.Box27ProofBank
open BB6.Agent49.Box27Residual
open BB6.Agent13.Box17 (slot)
open BB6.Agent49.Box27CanonicalFrontier (child)
"""
    for i, row in enumerate(rows):
        s += f"def p{i} : PartialMachine := {literal(row)}\n"
    names = ", ".join(f"p{i}" for i in range(len(rows)))
    s += f"""def openRows : List PartialMachine := [{names}]
def openLiterals : List Machine := openRows.map haltDefault
def OpenHypotheses (B : Nat) : Prop :=
  ∀ m, m ∈ openLiterals → WeightedBound B m
theorem openCount : openLiterals.length = {len(rows)} := by rfl

def assumedBank (B : Nat) (h : OpenHypotheses B) : Array (Certified B) := #[
"""
    s += ",\n".join(
        f"  ⟨p{i}, (oneHole_iff B p{i} (slot {row.index(-1)}) (by decide)).mpr "
        f"(h (haltDefault p{i}) (by simp [openLiterals,openRows]))⟩"
        for i, row in enumerate(rows))
    s += f"""
]
def proofBank (B : Nat) (h : OpenHypotheses B) : Array (Certified B) :=
  {NS}Bank.bank B ++ assumedBank B h
def tablesOf (B : Nat) (h : OpenHypotheses B) : Array PartialMachine :=
  tables B (proofBank B h)
def plainTables : Array PartialMachine :=
  {NS}Bank.known 0 ++ openRows.toArray
theorem tables_eq (B : Nat) (h : OpenHypotheses B) :
    tablesOf B h = plainTables := by
  apply Array.toList_inj.mp
  simp [tablesOf,proofBank,plainTables,{NS}Bank.known,tables,
    {NS}Bank.bank,{NS}Bank.fixedBank,{NS}Bank.synthBank,
    BB6.Agent49.Box27ReturnBank.bank,assumedBank,openRows,fromNever,conjugate]
theorem tablesGood (B : Nat) (h : OpenHypotheses B) (i : Nat) (q : PartialMachine)
    (hq : (tablesOf B h)[i]? = some q) :
    BB6.Agent49.Box27Slice.Good B q :=
  tables_good B (proofBank B h) i q hq
"""
    for i in range(len(rows)):
        s += f"""theorem literalChild{i} : child 14 19 (haltDefault p{i}) := by
  refine ⟨?_, by decide, by decide⟩
  intro s
  rcases s with ⟨q,b⟩
  revert q b
  decide
"""
    s += """theorem openLiterals_child (m : Machine) (hm : m ∈ openLiterals) :
    child 14 19 m := by
"""
    if not rows:
        s += "  simp [openLiterals,openRows] at hm\n"
    elif len(rows) == 1:
        s += """  have he : m = haltDefault p0 := by simpa [openLiterals,openRows] using hm
  rw [he]
  exact literalChild0
"""
    else:
        s += """  simp only [openLiterals,openRows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with """ + " | ".join(["rfl"] * len(rows)) + "\n"
        s += "".join(f"  · exact literalChild{i}\n" for i in range(len(rows)))
    s += f"#print axioms openLiterals_child\n#print axioms openCount\nend {RB}\n"
    (out / (PREFIX + "ResidualBank.lean")).write_text(s)


def parameterize(out, bound):
    """Change only proof plumbing, not the literal trees or their closed audits."""
    core = out / (PREFIX + "Core.lean")
    s = core.read_text().replace(f"import {PREFIX}Bank\n",
                                f"import {PREFIX}ResidualBank\n")
    old = f"def proofBank : Array PartialMachine := {NS}Bank.known {bound}"
    assert s.count(old) == 1
    s = s.replace(old, f"def proofBank : Array PartialMachine := {RB}.plainTables")
    start = s.index("theorem knownGood ")
    end = s.index("#print axioms knownGood", start)
    s = s[:start] + f"""theorem knownGood (B : Nat) (hopen : {RB}.OpenHypotheses B)
    (i : Nat) (q : PartialMachine) (h : known[i]? = some q) : Good B q := by
  have hc : BB6.Agent49.Box27LiteralBank.check ({RB}.tablesOf B hopen) known = true := by
    rw [{RB}.tables_eq B hopen]
    exact bankChecked
  exact BB6.Agent49.Box27LiteralBank.checked_good B ({RB}.tablesOf B hopen) known
    ({RB}.tablesGood B hopen) hc i q h
""" + s[end:]
    core.write_text(s)
    args = f"(B : Nat) (hB : {bound} ≤ B) (hopen : {RB}.OpenHypotheses B)"
    for part in sorted(out.glob(PREFIX + "Part*.lean")):
        s = part.read_text()
        pat = rf"theorem (g\d+) : Good {bound} (p\d+) := audit_sound {bound} known knownGood 6 \2 (t\d+) (c\d+)"
        def lift(m):
            g,p,t,c = m.groups()
            return (f"theorem {g} {args} : Good B {p} :=\n"
                    f"  audit_sound B known (knownGood B hopen) 6 {p} {t} "
                    f"({RES}.audit_mono hB known 6 {p} {t} {c})")
        s,n = re.subn(pat,lift,s)
        assert n > 0 and not re.search(rf"theorem g\d+ : Good {bound} ",s),part
        part.write_text(s)
    source = out / (PREFIX + "Source.lean")
    s = source.read_text()
    pat = rf"theorem (g\d+) : Good {bound} (.*?) :=\n  (BB6.Agent49.Box27Join.split(?:25|21)) {bound} (.*?) ((?:g\d+ ?)+)\n"
    def join(m):
        g,p,fn,pr,children=m.groups()
        return (f"theorem {g} {args} : Good B {p} :=\n  {fn} B {pr} "
                + " ".join(f"({x} B hB hopen)" for x in children.split()) + "\n")
    s,n = re.subn(pat,join,s)
    assert n > 0 and not re.search(rf"theorem g\d+ : Good {bound} ",s)
    s,n = re.subn(rf"theorem bound : Good {bound} base := (g\d+)",
                 lambda m: f"theorem bound {args} : Good B base := {m[1]} B hB hopen",s)
    assert n == 1
    s = s.replace("theorem source_bound (m : Machine)", f"theorem source_bound {args} (m : Machine)")
    s = s.replace(f": WeightedBound {bound} m := by", ": WeightedBound B m := by")
    s = s.replace("  apply bound m\n", "  apply bound B hB hopen m\n")
    s = s.replace("#print axioms bound\n", f"""theorem source_iff (B : Nat) (hB : {bound} ≤ B) :
    (∀ m, BB6.Agent49.Box27CanonicalFrontier.child 14 19 m → WeightedBound B m) ↔
      {RB}.OpenHypotheses B := by
  constructor
  · intro h m hm
    exact h m ({RB}.openLiterals_child m hm)
  · intro h m hm
    exact source_bound B hB h m hm
#print axioms source_iff
#print axioms bound
""")
    source.write_text(s)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("probe", type=Path)
    ap.add_argument("previous", type=Path)
    ap.add_argument("out", type=Path)
    args=ap.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    rows=[tuple(x["row"]) for x in json.loads(unique_file(args.probe,"unresolved_rows.json").read_text())]
    assert len(rows)==17 and len(set(rows))==17
    assert all(len(r)==12 and r.count(-1)==1 and all(x!=0 for x in r) for r in rows)
    base=list(orbit.KNOWN_ROWS)
    dyn=[tuple(x) for x in json.loads(unique_file(args.probe,"new_dynamic_rows.json").read_text())]
    assert [tuple(x) for x in json.loads(unique_file(args.probe,PREFIX+"KnownRows.json").read_text())]==base+dyn
    for p in args.probe.rglob("*.lean"):
        shutil.copy2(p,out/p.name)
    previous=json.loads(unique_file(args.previous,"status.json").read_text())
    retry={}
    for a in previous["attempts"]:
        if "unexpected certificate dimensions" in a.get("detail",""):
            retry.setdefault(tuple(a["row"]),[]).append(a["width"])
    known=set(base+dyn)
    extra=[];entries=[];modules=[COUNTER_MODULE];success=[];openrows=[]
    assert set(COUNTER_ROWS) <= set(rows)
    counter_ns="BB6.Agent49."+COUNTER_MODULE
    # No duplicated search for widths already known to hit a cap or the hole.
    for i,row in enumerate(rows):
        if row in known:
            continue
        if row in COUNTER_ROWS:
            v=COUNTER_ROWS[row]
            entry=f"fromNever B ({counter_ns}.table .{v}) ({counter_ns}.never .{v})"
            for r,e in ((row,entry),(orbit.ef_conjugate(row),f"conjugate B ({entry})")):
                if r not in known:
                    known.add(r);extra.append(r);entries.append(e)
            success.append(dict(row=row,descriptor="alternating-counter",module=COUNTER_MODULE,variant=v))
            continue
        # Run 46320803838 exhausted these exact descriptor tests on the
        # remaining literal rows. Preserve the explicit hypotheses instead
        # of repeating a known unsuccessful search.
        print("OPEN",row,flush=True)
        continue
        tests=[(f"recover-g{k}",orbit.gram(k)) for k in retry.get(row,[])]
        tests += [(f"mod-{k}-{m}-{b}",modword(k,m,b))
                  for k in (8,12,16) for m in (3,5,7,9,11,17)
                  for b in (2,-2)]
        for label,desc in tests:
            c=orbit.learn(row,desc,LIMIT)
            if c is None:
                continue
            module=f"Box27D14V19ModFAR{i:02d}"
            emit_far(out,module,row,c)
            modules.append(module)
            ns=f"BB6.Agent49.{module}"
            entry=f"fromNever B {ns}.table {ns}.never"
            for r,e in ((row,entry),(orbit.ef_conjugate(row),f"conjugate B ({entry})")):
                if r not in known:
                    known.add(r);extra.append(r);entries.append(e)
            success.append(dict(row=row,descriptor=label,states=len(c["seen"]),module=module))
            print("CLOSED",row,label,len(c["seen"]),flush=True)
            break
        else:
            print("OPEN",row,flush=True)
    openrows=[r for r in rows if r not in known]
    install_bank(out,modules,entries)
    emit_residual_bank(out,openrows)
    orbit.KNOWN_ROWS=tuple(base+extra+dyn+openrows)
    def no_new_proofs(prefix, proofs, output):
        assert not proofs, "replay unexpectedly needed new dynamic proofs"
    dynamic.write_bank=no_new_proofs
    tree,bound=orbit.discover(14,7,19,str(out))
    assert [tuple(x) for x in json.loads((out/(PREFIX+"KnownRows.json")).read_text())]==list(orbit.KNOWN_ROWS)
    orbit.emit(14,7,19,tree,bound,out,dynamic=True)
    compact(out/(PREFIX+"Source.lean"))
    parameterize(out,bound)
    report=dict(original_rows=len(rows),open_rows=openrows,success=success,finite_leaf_bound=bound,
                all_closed=not openrows,conditional_theorem=NS+".source_iff")
    (out/"residual-status.json").write_text(json.dumps(report,indent=2)+"\n")
    (out/"theorems.txt").write_text("\n".join([
        NS+".source_iff", NS+".source_bound", NS+".bound",
        RB+".openLiterals_child",RB+".openCount",RES+".audit_mono",RES+".oneHole_iff",
        *(counter_ns+"."+th for th in ("carry","next","arbitrary","never")),
        *(f"BB6.Agent49.{mod}.{th}" for mod in modules if mod != COUNTER_MODULE for th in ("checked","never"))
    ])+"\n")
    print(json.dumps(report,indent=2),flush=True)


if __name__=="__main__":
    main()
