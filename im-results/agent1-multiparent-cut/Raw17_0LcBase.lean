import Raw17Base
import Raw17_0Lc_0RbFARSourceConsumer
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent1Raw17_0Lc
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

theorem raw17_0lc_0rb_safe :
    ∀ m, compatible BB6Generated.Raw17_0Lc_0RbFAR.sourceTable m → WeightedBound 1000 m := by
  intro m hm
  exact weighted_never 1000 m (BB6Generated.Raw17_0Lc_0RbFAR.source_never m hm)
#print axioms raw17_0lc_0rb_safe

/-- The B1=0LC first-level child of Raw17; its next first query is C1. -/
def parent : PartialMachine :=
  refine BB6.Agent1Raw17.parent (1,true) (some ⟨false,false,2⟩)

theorem parent_root :
    parent initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne BB6.Agent1Raw17.parent (1,true)
    (some ⟨false,false,2⟩) (by decide) BB6.Agent1Raw17.parent_root

theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine BB6.Agent1Raw17.parent (1,true)
    ⟨false,false,2⟩ BB6.Agent1Raw17.parent_nohalt

theorem parent_support : TNFSupport parent 3 :=
  refine_support BB6.Agent1Raw17.parent (1,true) ⟨false,false,2⟩ 3 3
    BB6.Agent1Raw17.parent_support (by decide) (by decide) (by decide)

theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 1000 parent 4 (2,true) = true := by decide

def child (mv : Move) : PartialMachine := refine parent (2,true) (some mv)

theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 3 mv) := by
  change TNFSupport (child mv) (max 3 (mv.next.val+1))
  exact refine_support parent (2,true) mv 3 (max 3 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (2,true) (some mv) (by decide) parent_root

theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (2,true) mv parent_nohalt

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

end BB6.Agent1Raw17_0Lc
