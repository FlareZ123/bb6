#!/usr/bin/env python3
"""Instantiate the 121-to-120 parent reduction with the accepted 12/19 child."""
from pathlib import Path
import re
import sys


def main(discovery_log, output):
    log = Path(discovery_log).read_text(encoding="utf-8")
    match = re.search(r"complete child bound (\d+)", log)
    if match is None:
        raise SystemExit("could not extract 'complete child bound N' from discovery log")
    child_bound = int(match.group(1))
    source = f"""import Box27D12V19Canonical120
import Box27Orbit12V19Source

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48.Box27D12V19Canonical120Source
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49.Box27CanonicalD12Reduction

/-- The source-checked 12/19 child Cover, at the exact generated bound. -/
theorem sourceChildBound : ChildBound {child_bound} 12 19 := by
  intro m hm
  exact BB6.Agent49.Box27Orbit12V19.source_bound m hm

/-- The 12/19 child proof removes exactly one obligation from the 121-key
Raw10 Box27 parent residual, leaving the 120 canonical child Covers. -/
theorem cover_iff_remaining120_of_source (C : Nat)
    (hC : max 423 {child_bound} ≤ C)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18)
    (h20 : ChildBound 255 12 20)
    (h03 : ChildBound 423 12 3) (h17 : ChildBound 391 12 17) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound C m) ↔
    (∀ d v : Fin 25,
      BB6.Agent48.Box27D12V19Canonical120.remaining120 d v = true →
        ChildBound C d v) := by
  exact BB6.Agent48.Box27D12V19Canonical120.cover_iff_remaining120
    C {child_bound} hC h02 h04 h18 h1418 h20 h03 h17 sourceChildBound

#print axioms sourceChildBound
#print axioms cover_iff_remaining120_of_source
end BB6.Agent48.Box27D12V19Canonical120Source
"""
    Path(output).write_text(source, encoding="utf-8")
    print(f"generated Canonical120 source adapter at child bound {child_bound}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: generate_12v19_canonical120.py DISCOVERY_LOG OUTPUT_LEAN")
    main(sys.argv[1], sys.argv[2])
