import Raw34CompactPlan

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23C1ZeroLE.Bound11768

/-- The 11768 cap leaf has only the F1 transition open.  Its halt completion
halts after 2373 steps; every move completion has no halt instruction.
The first-one weighted delay set of the halt completion is exactly {0},
so this is a weighted 2374 leaf. -/
def p : PartialMachine :=
  table [21, 7, 22, 8, 11, 6, 16, 23, 18, 14, 3, 0]

theorem check : compactCheck 2374 p (.last (5,true) 2373) = true := by
  decide +kernel

theorem cover : Cover (WeightedBound 2374) p :=
  compactCheck_sound 2374 p (.last (5,true) 2373) check

#print axioms check
#print axioms cover

end BB6.Agent23C1ZeroLE.Bound11768
