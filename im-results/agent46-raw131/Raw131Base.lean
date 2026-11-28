import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut
def afterB : PartialMachine := refine root (1,false) (some ⟨true,true,2⟩)
def afterC : PartialMachine := refine afterB (2,false) (some ⟨false,true,3⟩)
def parent : PartialMachine := refine afterC (3,false) (some ⟨false,false,4⟩)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _
      (weightedTNFNoAssignedHalt_refine _ _ _ firstOneCylinder_no_assigned_halt))
theorem parent_support : TNFSupport parent 5 := by
  have h0 : TNFSupport root 2 := by
    simpa [root] using firstOneCylinder_tnf_support
  have h1 : TNFSupport afterB 3 :=
    refine_support root (1,false) ⟨true,true,2⟩ 2 3 h0 (by decide) (by decide) (by decide)
  have h2 : TNFSupport afterC 4 :=
    refine_support afterB (2,false) ⟨false,true,3⟩ 3 4 h1 (by decide) (by decide) (by decide)
  exact refine_support afterC (3,false) ⟨false,false,4⟩ 4 5 h2 (by decide) (by decide) (by decide)
def child (mv : Move) : PartialMachine := refine parent (4,false) (some mv)
theorem compatible_quotient (m : Machine) (hm : compatible parent m) :
    TNFQuotientCompatible parent m := by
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
end BB6.Agent46Raw131
