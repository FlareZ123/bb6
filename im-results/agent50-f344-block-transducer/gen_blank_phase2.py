#!/usr/bin/env python3
"""Compose blank-to-phase-one with bridge one and the phase-two GPath."""
import argparse
import re
from pathlib import Path

def last_axiom_name(path):
    names = re.findall(r"^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$", path.read_text(), re.M)
    if not names:
        raise SystemExit(f"{path} has no final #print axioms theorem")
    return names[-1]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("phase2_calls", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    p2 = last_axiom_name(args.phase2_calls)
    source = f"""import Bridge0Endpoint
import Bridge1Endpoint
import Phase2Calls
import PhasePrefixes
import BlankPadding

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

theorem blank_to_phase2_preEvent :
    EqExec ⟨0,[],[]⟩
      (phase2_preEvent_bridge BB6.Agent50F344Finite.Phase2.finalBits) := by
  exact eqExec_compose
    (eqExec_compose blank_to_phase1_preEvent bridge1_entry)
    (exec_eq (phase2_prefix _ _ (BB6.Agent50F344Finite.Phase2.{p2} [])))

#print axioms blank_to_phase2_preEvent

end BB6.Agent50F344Finite
"""
    args.output.write_text(source)
    print(f"composed blank-to-phase2; Phase2 path={p2}")

if __name__ == "__main__":
    main()
