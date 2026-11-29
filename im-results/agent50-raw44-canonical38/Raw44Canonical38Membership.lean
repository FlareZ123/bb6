import Raw112Canonical38AfterRaw39

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Exact literal membership gate for Agent16's seven-hole Raw44 parent in the
source-accepted Raw112-after-Raw39 Canonical38 roster.  This file intentionally
defines the twelve-slot table directly, so the result does not depend on any
Raw44 experimental generator or its local namespace.
-/

namespace BB6.Agent50Raw44Canonical38

open BB6Coverage BB6.Agent31FourHoleRoster

/-- Literal Raw44 parent: 1RB---_1RC---_0RD---_1LD1LB_------_------. -/
def raw44Parent : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨true,false,1⟩)
  | _, _ => none

noncomputable abbrev roster38 :=
  BB6.Agent10Raw112Canonical38AfterRaw39.roster38

/-- Raw44 occurs exactly once in the accepted 38-entry roster. -/
theorem raw44_occurs_once :
    (roster38.filter (fun e => sameTable e.2 raw44Parent)).length = 1 := by
  decide

#print axioms raw44_occurs_once

end BB6.Agent50Raw44Canonical38
