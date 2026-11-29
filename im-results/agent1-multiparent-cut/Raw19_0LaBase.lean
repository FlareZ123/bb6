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

/-- Split the isolated C1=0LA cylinder at its authentic next query A1. -/
def child (mv : Move) : PartialMachine := refine parent (0,true) (some mv)

theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 3 mv) := by
  change TNFSupport (child mv) (max 3 (mv.next.val+1))
  exact refine_support parent (0,true) mv 3 (max 3 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (0,true) (some mv) (by decide) parent_root

theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (0,true) mv parent_nohalt

theorem compatible_quotient_of_compatible (p : PartialMachine) (m : Machine)
    (hm : compatible p m) : TNFQuotientCompatible p m :=
  BB6.Agent1Raw19.compatible_quotient_of_compatible p m hm

end BB6.Agent1Raw19_0La
