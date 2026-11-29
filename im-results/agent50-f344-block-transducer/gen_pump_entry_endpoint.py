#!/usr/bin/env python3
"""Emit the Lean endpoint theorem joining blank-to-phase3 to the local pump."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from gen_phase_prefixes import generate
from gen_finite_calls import bools, bl

WIDTH = 8192
PHASE3_CALLS = 30_698_655_160_586
PUMP_ENTRY_STEPS = 35_699_765

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dag", type=Path)
    ap.add_argument("metadata", type=Path)
    ap.add_argument("phase3_calls", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    rows = args.dag.read_text().splitlines()
    if not rows:
        raise SystemExit("empty pump-entry DAG")
    fields = rows[-1].split()
    if len(fields) < 9:
        raise SystemExit(f"malformed pump-entry root: {fields}")
    n, q, h, w, Q, H, W, cost, child_count, *children = fields
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    meta = json.loads(args.metadata.read_text())
    expected = {
        "n": WIDTH, "q": meta["start_q"], "h": meta["start_h"],
        "w": meta["start_word"], "Q": meta["end_q"], "H": meta["end_h"],
        "cost": PUMP_ENTRY_STEPS,
    }
    actual = {"n": n, "q": q, "h": h, "w": w, "Q": Q, "H": H, "cost": cost}
    if child_count != len(children) or actual != expected or meta["steps"] != PUMP_ENTRY_STEPS:
        raise SystemExit(f"pump-entry DAG/metadata mismatch: {actual}")
    if len(W) != WIDTH:
        raise SystemExit("bad pump-entry endpoint word width")
    path_names = [x for x in args.phase3_calls.read_text().splitlines()
                  if x.startswith("#print axioms ")]
    if not path_names:
        raise SystemExit("Phase3Calls.lean has no final #print axioms theorem")
    path_name = path_names[-1].split()[-1]
    _, phase3_goal, _, _, start_data = generate(0, 3, PHASE3_CALLS, 3, with_data=True)
    start_word = int(w[::-1], 2)
    end_word = int(W[::-1], 2)
    start_left = bools(start_data["left"])
    start_right = bools(start_data["right"])
    start_sentinel = bl(start_data["sentinel"])
    # Match the pre-event's exact normal form when the left prefix is empty.
    start_left_target = (
        f"({start_left} ++ ({start_sentinel} :: Phase3.finalBits))"
        if start_data["left"]
        else f"({start_sentinel} :: Phase3.finalBits)"
    )
    start_left_pad = f"(entryPumpSummary.a.h - ({len(start_data['left']) + 1} + Phase3.finalBits.length))"
    start_right_pad = f"(8192 - entryPumpSummary.a.h - {len(start_data['right'])})"
    source = f"""import BlankPhase3
import Phase3Calls
import PhasePrefixes
import BlankPadding
import HierBlock
import HierEntryPumpW{WIDTH}
import HierPumpAccepted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

def phase3_preEvent_entry (t : List Bool) : Z0 := {phase3_goal}

def entryPumpSummary : Summary :=
  ⟨⟨{q},{h+1},{start_word}⟩,⟨{Q},{H+1},{end_word}⟩,{cost}⟩

theorem entryPumpSummary_good : Good table {WIDTH} entryPumpSummary :=
  BB6.Agent50HierBlock.EntryPump.bankGood{WIDTH} 0 entryPumpSummary (by decide)

theorem entryPump_exec :
    Exec (cfg {WIDTH} entryPumpSummary.a [] []) (cfg {WIDTH} entryPumpSummary.b [] []) :=
  ⟨entryPumpSummary.cost,by decide,entryPumpSummary_good [] []⟩

theorem entryPump_start_left_padded :
    (cfg {WIDTH} entryPumpSummary.a [] []).l =
      {start_left_target} ++ List.replicate {start_left_pad} false := by decide

theorem entryPump_start_right_padded :
    (cfg {WIDTH} entryPumpSummary.a [] []).r =
      {start_right} ++ List.replicate {start_right_pad} false := by decide

theorem entryPump_start_eq :
    ZEq (cfg {WIDTH} entryPumpSummary.a [] [])
      (phase3_preEvent_entry BB6.Agent50F344Finite.Phase3.finalBits) := by
  refine ⟨rfl, ?_, ?_⟩
  · change WordEq (cfg {WIDTH} entryPumpSummary.a [] []).l {start_left_target}
    rw [entryPump_start_left_padded]
    simpa only [List.nil_append, List.cons_append] using word_symm (word_append_zeros {start_left_target} {start_left_pad})
  · change WordEq (cfg {WIDTH} entryPumpSummary.a [] []).r {start_right}
    rw [entryPump_start_right_padded]
    simpa only [List.nil_append, List.cons_append] using word_symm (word_append_zeros {start_right} {start_right_pad})

def entryPumpEnd : Z0 := cfg {WIDTH} entryPumpSummary.b [] []
def entryPumpTail : List Bool := entryPumpEnd.l.drop 153

theorem entryPump_end_left : entryPumpEnd.l.take 153 = pumpWindow := by decide

theorem entryPump_end_right :
    entryPumpEnd.r = List.replicate ({WIDTH} - entryPumpSummary.b.h) false := by decide

theorem entryPump_end_eq :
    ZEq entryPumpEnd ⟨1,pumpWindow++entryPumpTail,[]⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold WordEq entryPumpTail
    intro n
    have heq : entryPumpEnd.l = pumpWindow ++ entryPumpTail := by
      calc
        entryPumpEnd.l = entryPumpEnd.l.take 153 ++ entryPumpEnd.l.drop 153 :=
          (List.take_append_drop 153 entryPumpEnd.l).symm
        _ = pumpWindow ++ entryPumpTail := by rw [entryPump_end_left]; rfl
    rw [heq]
    rfl
  · change WordEq entryPumpEnd.r []
    rw [entryPump_end_right]
    simpa only [List.nil_append, List.cons_append] using word_symm (word_append_zeros [] ({WIDTH} - entryPumpSummary.b.h))

theorem blank_to_pump :
    EqExec ⟨0,[],[]⟩ (pumpFamily 1 pumpWindow pumpWord entryPumpTail 0) :=
  eqExec_compose blank_to_phase3_preEvent
    (eqExec_padding entryPump_start_eq entryPump_end_eq (exec_eq entryPump_exec))

theorem f344_never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  f344_never_of_entry entryPumpTail blank_to_pump m hm

#print axioms entryPumpSummary_good
#print axioms entryPump_exec
#print axioms entryPump_start_left_padded
#print axioms entryPump_start_right_padded
#print axioms entryPump_start_eq
#print axioms entryPump_end_eq
#print axioms blank_to_pump
#print axioms f344_never

end BB6.Agent50F344Finite
"""
    args.output.write_text(source)
    print(f"pump entry source generated: q/h={q}/{h}->{Q}/{H}, steps={cost}, Phase3 path={path_name}")

if __name__ == "__main__":
    main()
