import Raw17_0Lc_0Rd_0Rd_0Le_0RfBase
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut
open BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf

/-- Raw17 with D1=0LE, E0=0RF, F0=1LE; the next first query is E0. -/
def parent : PartialMachine := child ⟨true,false,4⟩

theorem parent_root :
    parent initialSlot = some (some ⟨true,true,1⟩) := by
  simpa [parent] using (child_root (⟨true,false,4⟩ : Move))

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  simpa [parent] using (child_nohalt (⟨true,false,4⟩ : Move))

theorem parent_support : TNFSupport parent 6 := by
  simpa [parent, nextCut] using (child_support (⟨true,false,4⟩ : Move))

/-- After nine steps, the first unassigned query is E0. -/
theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 1000 parent 9 (4,false) = true := by
  decide

/-- Split the isolated F0=1LE cylinder at its authentic next query E0. -/
def child (mv : Move) : PartialMachine := refine parent (4,false) (some mv)

theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 6 mv) := by
  change TNFSupport (child mv) (max 6 (mv.next.val+1))
  exact refine_support parent (4,false) mv 6 (max 6 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (4,false) (some mv) (by decide) parent_root

theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (4,false) mv parent_nohalt

end BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le
