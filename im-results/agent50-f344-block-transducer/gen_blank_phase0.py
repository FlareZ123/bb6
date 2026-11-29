#!/usr/bin/env python3
"""Generate the Lean composition from the blank anchor through phase-0's first exceptional event."""
import argparse
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from gen_phase_prefixes import generate

PHASE0_CALLS = 23_572_119_538

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("phase_calls", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    calls = args.phase_calls.read_text()
    if "def finalBits : List Bool := tailBits finalBlocks []" not in calls:
        raise SystemExit("Phase0Calls.lean does not expose its exact finalBits endpoint")
    matches = re.findall(r"^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$", calls, re.M)
    if not matches:
        raise SystemExit("Phase0Calls.lean has no final #print axioms theorem")
    path_name = matches[-1]
    _, goal, n, macro_count = generate(0, 10, PHASE0_CALLS, 0)
    if n < 10 or macro_count <= 0:
        raise SystemExit(f"unexpected phase-0 prefix generation result: {(n, macro_count)}")
    text = f"""import AnchorEndpoint
import Phase0Calls
import PhasePrefixes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

def phase0_preEvent (t : List Bool) : Z0 := {goal}

theorem blank_to_phase0_preEvent :
    EqExec ⟨0,[],[]⟩
      (phase0_preEvent BB6.Agent50F344Finite.Phase0.finalBits) := by
  exact eqExec_compose anchor_entry
    (exec_eq (phase0_prefix _ _ (BB6.Agent50F344Finite.Phase0.{path_name} [])))

#print axioms blank_to_phase0_preEvent

end BB6.Agent50F344Finite
"""
    args.output.write_text(text)
    print(f"phase0 path theorem={path_name}; controller macro count={macro_count}; wrote {args.output}")

if __name__ == "__main__":
    main()
