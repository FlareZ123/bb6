import Raw134RfBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1Raw134Rf_0Lf
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent46CanonicalCut BB6.Agent10ZipAudit

def parent : PartialMachine := BB6.Agent1Raw134Rf.child ⟨false,false,5⟩
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) :=
  BB6.Agent1Raw134Rf.child_root ⟨false,false,5⟩
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  BB6.Agent1Raw134Rf.child_nohalt ⟨false,false,5⟩
theorem parent_support : TNFSupport parent 6 :=
  BB6.Agent1Raw134Rf.child_support ⟨false,false,5⟩
theorem parent_query : zipQueryOK 3000 parent 7 (5,true) = true := by decide

def child (mv : Move) : PartialMachine := refine parent (5,true) (some mv)

theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 6 mv) := by
  change TNFSupport (child mv) (max 6 (mv.next.val+1))
  exact refine_support parent (5,true) mv 6 (max 6 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (5,true) (some mv) (by decide) parent_root

theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (5,true) mv parent_nohalt

theorem compatible_quotient_of_compatible (p : PartialMachine) (m : Machine)
    (hm : compatible p m) : TNFQuotientCompatible p m :=
  BB6.Agent1Raw134Rf.compatible_quotient_of_compatible p m hm
end BB6.Agent1Raw134Rf_0Lf
