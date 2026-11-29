#!/usr/bin/env python3
"""Emit the Lean source certificate and blank-to-phase-1 composition for bridge zero."""
import argparse
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from gen_phase_prefixes import generate

WIDTH = 4096
PHASE1_CALLS = 1_654_991_712

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("dag", type=Path)
    ap.add_argument("metadata", type=Path)
    ap.add_argument("phase1_calls", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()

    rows = args.dag.read_text().splitlines()
    if not rows:
        raise SystemExit("empty bridge-zero hierarchy DAG")
    f = rows[-1].split()
    if len(f) < 9:
        raise SystemExit(f"malformed bridge-zero root: {f}")
    n, q, h, w, Q, H, W, cost, child_count, *children = f
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    m = json.loads(args.metadata.read_text())
    expected = {
        "n": m["width"], "q": m["start_q"], "h": m["start_h"],
        "w": m["start_word"], "Q": m["end_q"], "H": m["end_h"],
        "W": m["end_word"], "cost": m["steps"],
    }
    actual = {"n": n, "q": q, "h": h, "w": w, "Q": Q, "H": H, "W": W, "cost": cost}
    if child_count != len(children) or actual != expected:
        raise SystemExit(f"bridge-zero root/metadata mismatch: {actual}")
    if n != WIDTH:
        raise SystemExit(f"unexpected bridge-zero width {n}")
    names = re.findall(r"^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$", args.phase1_calls.read_text(), re.M)
    if not names:
        raise SystemExit("Phase1Calls.lean has no final #print axioms theorem")
    path_name = names[-1]
    _, phase1_goal, phase1_n, phase1_macro_count = generate(1, 2, PHASE1_CALLS, 1)
    if phase1_n < 2 or phase1_macro_count <= 0:
        raise SystemExit(f"unexpected phase-one prefix generation: {(phase1_n, phase1_macro_count)}")

    start_word = int(w[::-1], 2)
    end_word = int(W[::-1], 2)
    text = f"""import BlankPhase0
import Phase1Calls
import PhasePrefixes
import BlankPadding
import HierBlock
import HierBridge0W{WIDTH}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

def bridge0Summary : Summary :=
  ⟨⟨{q}, {h+1}, {start_word}⟩, ⟨{Q}, {H+1}, {end_word}⟩, {cost}⟩

theorem bridge0Summary_good : Good table {WIDTH} bridge0Summary :=
  BB6.Agent50HierBlock.Bridge0.bankGood{WIDTH} 0 bridge0Summary (by decide)

theorem bridge0_exec :
    Exec (cfg {WIDTH} bridge0Summary.a [] []) (cfg {WIDTH} bridge0Summary.b [] []) :=
  ⟨bridge0Summary.cost, by decide, bridge0Summary_good [] []⟩

theorem bridge0_start_eq :
    ZEq (cfg {WIDTH} bridge0Summary.a [] [])
      (phase0_preEvent BB6.Agent50F344Finite.Phase0.finalBits) := by
  decide

theorem bridge0_end_eq :
    ZEq (cfg {WIDTH} bridge0Summary.b [] [])
      (frontB 1 BB6.Agent50F344Finite.Phase1.initialBits) := by
  decide

theorem bridge0_entry :
    EqExec (phase0_preEvent BB6.Agent50F344Finite.Phase0.finalBits)
      (frontB 1 BB6.Agent50F344Finite.Phase1.initialBits) :=
  eqExec_padding bridge0_start_eq bridge0_end_eq (exec_eq bridge0_exec)

def phase1_preEvent (t : List Bool) : Z0 := {phase1_goal}

theorem blank_to_phase1_preEvent :
    EqExec ⟨0,[],[]⟩
      (phase1_preEvent BB6.Agent50F344Finite.Phase1.finalBits) := by
  exact eqExec_compose
    (eqExec_compose blank_to_phase0_preEvent bridge0_entry)
    (exec_eq (phase1_prefix _ _ (BB6.Agent50F344Finite.Phase1.{path_name} [])))

#print axioms bridge0Summary_good
#print axioms bridge0_exec
#print axioms bridge0_entry
#print axioms blank_to_phase1_preEvent

end BB6.Agent50F344Finite
"""
    args.output.write_text(text)
    print(f"bridge0 root q/h {q}/{h}->{Q}/{H}, steps={cost}; "
          f"phase1 path={path_name}, generated n={phase1_n}, macros={phase1_macro_count}")

if __name__ == "__main__":
    main()
