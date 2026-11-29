#!/usr/bin/env python3
"""Emit a source-checkable F344 inter-phase bridge endpoint theorem."""
import argparse
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from gen_phase_prefixes import generate

SPECS = {
    1: (1, 2, 1_654_991_712, 0, 4),
    2: (0, 4, 910_086_158_573, 0, 3),
}
WIDTH = 4096

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("phase", type=int, choices=(1, 2))
    ap.add_argument("dag", type=Path)
    ap.add_argument("metadata", type=Path)
    ap.add_argument("phase_calls", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    phase = args.phase
    mode, n0, calls, next_mode, next_n = SPECS[phase]
    rows = args.dag.read_text().splitlines()
    if not rows:
        raise SystemExit("empty hierarchical bridge DAG")
    fields = rows[-1].split()
    if len(fields) < 9:
        raise SystemExit(f"malformed DAG root: {fields}")
    n, q, h, w, Q, H, W, cost, child_count, *children = fields
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    meta = json.loads(args.metadata.read_text())
    expected = {
        "n": meta["width"], "q": meta["start_q"], "h": meta["start_h"],
        "w": meta["start_word"], "Q": meta["end_q"], "H": meta["end_h"],
        "W": meta["end_word"], "cost": meta["steps"],
    }
    actual = {"n": n, "q": q, "h": h, "w": w, "Q": Q, "H": H, "W": W, "cost": cost}
    if child_count != len(children) or actual != expected:
        raise SystemExit(f"bridge root/metadata mismatch: {actual}")
    if n != WIDTH or meta["phase"] != phase:
        raise SystemExit("wrong bridge width or phase metadata")
    names = re.findall(r"^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$", args.phase_calls.read_text(), re.M)
    if not names:
        raise SystemExit("phase call file has no final #print axioms theorem")
    path_name = names[-1]
    _, start_goal, _, _ = generate(mode, n0, calls, phase)
    start_word = int(w[::-1], 2)
    end_word = int(W[::-1], 2)
    phase_name = f"Phase{phase}"
    next_phase = f"Phase{phase+1}"
    if next_mode == 1:
        next_frontier = f"frontB {next_n-1} BB6.Agent50F344Finite.{next_phase}.initialBits"
    else:
        next_frontier = f"ent B 6 (sixes {next_n-1} ++ false::BB6.Agent50F344Finite.{next_phase}.initialBits) []"
    source = f"""import {phase_name}Calls
import {next_phase}Calls
import PhasePrefixes
import BlankPadding
import HierBlock
import HierBridge{phase}W{WIDTH}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

def phase{phase}_preEvent_bridge (t : List Bool) : Z0 := {start_goal}

def bridge{phase}Summary : Summary :=
  ⟨⟨{q},{h+1},{start_word}⟩,⟨{Q},{H+1},{end_word}⟩,{cost}⟩

theorem bridge{phase}Summary_good : Good table {WIDTH} bridge{phase}Summary :=
  BB6.Agent50HierBlock.Bridge{phase}.bankGood{WIDTH} 0 bridge{phase}Summary (by decide)

theorem bridge{phase}_exec :
    Exec (cfg {WIDTH} bridge{phase}Summary.a [] []) (cfg {WIDTH} bridge{phase}Summary.b [] []) :=
  ⟨bridge{phase}Summary.cost,by decide,bridge{phase}Summary_good [] []⟩

theorem bridge{phase}_start_eq :
    ZEq (cfg {WIDTH} bridge{phase}Summary.a [] [])
      (phase{phase}_preEvent_bridge Phase{phase}.finalBits) := by decide

theorem bridge{phase}_end_eq :
    ZEq (cfg {WIDTH} bridge{phase}Summary.b [] [])
      ({next_frontier}) := by decide

theorem bridge{phase}_entry :
    EqExec (phase{phase}_preEvent_bridge Phase{phase}.finalBits)
      ({next_frontier}) :=
  eqExec_padding bridge{phase}_start_eq bridge{phase}_end_eq (exec_eq bridge{phase}_exec)

#print axioms bridge{phase}Summary_good
#print axioms bridge{phase}_exec
#print axioms bridge{phase}_entry
#print axioms phase{phase}_prefix
#print axioms Phase{phase}.{path_name}

end BB6.Agent50F344Finite
"""
    args.output.write_text(source)
    print(f"bridge{phase} source endpoint generated: steps={cost}, Phase{phase} path={path_name}")

if __name__ == "__main__":
    main()
