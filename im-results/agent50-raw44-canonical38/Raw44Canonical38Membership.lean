import Raw47Canonical37ConditionalAfterRaw112

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Exact literal membership gate for Agent16's seven-hole Raw44 parent in both
the authenticated Raw112-after-Raw39 Canonical38 base roster and the current
Raw47-after-Raw112 Canonical37 roster.  The twelve-slot table is defined
directly, independently of Raw44's experimental generators.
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
  BB6.Agent29Raw47AfterRaw112Conditional.baseRoster

noncomputable abbrev roster37 :=
  BB6.Agent29Raw47AfterRaw112Conditional.roster37

/-- Raw44 occurs exactly once before the accepted Raw47 removal. -/
theorem raw44_occurs_once_in_roster38 :
    (roster38.filter (fun e => sameTable e.2 raw44Parent)).length = 1 := by
  decide

/-- Raw44 survives Raw47 and occurs exactly once in the current 37-entry
    global residual roster. -/
theorem raw44_occurs_once :
    (roster37.filter (fun e => sameTable e.2 raw44Parent)).length = 1 := by
  decide

#print axioms raw44_occurs_once_in_roster38
#print axioms raw44_occurs_once

end BB6.Agent50Raw44Canonical38
