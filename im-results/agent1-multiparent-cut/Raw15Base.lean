import Agent46CanonicalCut
import Q00400ASourceConsumer
import Q00400BSourceConsumer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1Raw15
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut
theorem q00400a_safe :
    ∀ m, compatible BB6Generated.Q00400A.sourceTable m → WeightedBound 1000 m := by
  intro m hm
  exact weighted_never 1000 m (BB6Generated.Q00400A.source_never m hm)
theorem q00400b_safe :
    ∀ m, compatible BB6Generated.Q00400B.sourceTable m → WeightedBound 1000 m := by
  intro m hm
  exact weighted_never 1000 m (BB6Generated.Q00400B.source_never m hm)
#print axioms q00400a_safe
#print axioms q00400b_safe
def afterB : PartialMachine := refine root (1,false) (some ⟨true,true,2⟩)
def parent : PartialMachine := refine afterB (2,false) (some ⟨false,false,1⟩)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _ firstOneCylinder_no_assigned_halt)
theorem parent_support : TNFSupport parent 3 := by
  have h0 : TNFSupport root 2 := by
    simpa [root] using firstOneCylinder_tnf_support
  have h1 : TNFSupport afterB 3 :=
    refine_support root (1,false) ⟨true,true,2⟩ 2 3 h0 (by decide) (by decide) (by decide)
  exact refine_support afterB (2,false) ⟨false,false,1⟩ 3 3 h1 (by decide) (by decide) (by decide)
theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 1000 parent 3 (1,true) = true := by decide
def child (mv : Move) : PartialMachine := refine parent (1,true) (some mv)
theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 3 mv) := by
  change TNFSupport (child mv) (max 3 (mv.next.val+1))
  exact refine_support parent (1,true) mv 3 (max 3 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (1,true) (some mv) (by decide) parent_root
theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (1,true) mv parent_nohalt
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
end BB6.Agent1Raw15
