import Raw133Base
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1Raw133_0Re_0Lf
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

def prev : PartialMachine := BB6.Agent1Raw133.child ⟨false,true,4⟩
def parent : PartialMachine := refine prev (4,true) (some ⟨false,false,5⟩)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine _ _ _ (BB6.Agent1Raw133.child_nohalt ⟨false,true,4⟩)
theorem parent_support : TNFSupport parent 6 := by
  have h : TNFSupport prev 5 := BB6.Agent1Raw133.child_support ⟨false,true,4⟩
  exact refine_support prev (4,true) ⟨false,false,5⟩ 5 6 h (by decide) (by decide) (by decide)
theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 120000 parent 6 (5,false) = true := by decide
def child (mv : Move) : PartialMachine := refine parent (5,false) (some mv)
theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 6 mv) := by
  change TNFSupport (child mv) (max 6 (mv.next.val+1))
  exact refine_support parent (5,false) mv 6 (max 6 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (5,false) (some mv) (by decide) parent_root
theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (5,false) mv parent_nohalt
theorem compatible_quotient_of_compatible (p : PartialMachine) (m : Machine)
    (hm : compatible p m) : TNFQuotientCompatible p m :=
  BB6.Agent1Raw133.compatible_quotient_of_compatible p m hm
end BB6.Agent1Raw133_0Re_0Lf
