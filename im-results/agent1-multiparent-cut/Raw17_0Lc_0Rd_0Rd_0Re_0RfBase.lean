import Raw17_0Lc_0Rd_0Rd_0ReBase
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

/-- Raw17 with B1=0LC, C1=0RD, D0=0RD, D1=0RE, and E0=0RF; the next first query is F0. -/
def parent : PartialMachine :=
  refine BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent (4,false) (some ⟨false,true,5⟩)

theorem parent_root :
    parent initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent
    (4,false) (some ⟨false,true,5⟩) (by decide)
    BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent_root

theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine
    BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent (4,false) ⟨false,true,5⟩
    BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent_nohalt

theorem parent_support : TNFSupport parent 6 :=
  refine_support BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent (4,false)
    ⟨false,true,5⟩ 5 6
    BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent_support
    (by decide) (by decide) (by decide)

theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 1000 parent 8 (5,false) = true := by decide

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
    (hm : compatible p m) : TNFQuotientCompatible p m := by
  let e : StatePerm := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  refine ⟨e,rfl,?_⟩
  have he : renameTable e m = m := by
    funext s
    rcases s with ⟨q,b⟩
    unfold renameTable
    change (m (q,b)).map (renameMove e) = m (q,b)
    cases h : m (q,b) with
    | none => rfl
    | some mv => cases mv <;> rfl
  rw [he]
  exact hm

end BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf
