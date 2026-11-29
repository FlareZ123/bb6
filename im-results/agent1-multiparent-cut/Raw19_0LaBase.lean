import Raw19Base

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent1Raw19_0La
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent1Raw19

/-- The exact C1=0LA first-level cylinder of Raw19. -/
def parent : PartialMachine := child ⟨false,false,0⟩

theorem parent_root :
    parent initialSlot = some (some ⟨true,true,1⟩) := by
  simpa [parent] using (child_root (⟨false,false,0⟩ : Move))

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  simpa [parent] using (child_nohalt (⟨false,false,0⟩ : Move))

theorem parent_support : TNFSupport parent 3 := by
  simpa [parent, nextCut] using (child_support (⟨false,false,0⟩ : Move))

/-- After the four-step prefix, the first unassigned query is A1. -/
theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 1000 parent 4 (0,true) = true := by
  decide

end BB6.Agent1Raw19_0La
