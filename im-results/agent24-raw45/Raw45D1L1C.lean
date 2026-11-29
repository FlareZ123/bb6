import Raw45SwapWeighted
import Raw45D2AutoDA
import Raw45D2AutoDB
import Raw45D2AutoDC
import Raw45D2AutoDD
import Raw45D2AutoDE
import Raw45D2AutoDF
import Raw45D2AutoDG
import Raw45D2AutoDH
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D1L1C
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

def parent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | _ => none

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- Literal 25-way split at the first C1 query, including all E/F conjugates. -/
def tree : Hybrid 10000 :=
  .split 7 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoDA.parent BB6.Agent24Raw45D2AutoDA.cover,
    .closed (.cycle 1 24 true (-1)),
    .closed (.cycle 10 1 false (0)),
    .closed (.cycle 1 14 true (0)),
    .covered BB6.Agent24Raw45D2AutoDB.parent BB6.Agent24Raw45D2AutoDB.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoDB.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoDB.cover),
    .covered BB6.Agent24Raw45D2AutoDC.parent BB6.Agent24Raw45D2AutoDC.cover,
    .closed (.cycle 1 15 true (1)),
    .closed (.cycle 25 1 false (7)),
    .closed (.cycle 1 11 true (1)),
    .covered BB6.Agent24Raw45D2AutoDD.parent BB6.Agent24Raw45D2AutoDD.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoDD.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoDD.cover),
    .covered BB6.Agent24Raw45D2AutoDE.parent BB6.Agent24Raw45D2AutoDE.cover,
    .closed (.cycle 7 7 false (1)),
    .closed (.cycle 8 4 true (-1)),
    .closed (.cycle 11 1 false (-1)),
    .covered BB6.Agent24Raw45D2AutoDF.parent BB6.Agent24Raw45D2AutoDF.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoDF.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoDF.cover),
    .covered BB6.Agent24Raw45D2AutoDG.parent BB6.Agent24Raw45D2AutoDG.cover,
    .closed (.cycle 6 2 true (1)),
    .closed (.cycle 2 8 true (1)),
    .closed (.cycle 1 11 true (1)),
    .covered BB6.Agent24Raw45D2AutoDH.parent BB6.Agent24Raw45D2AutoDH.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoDH.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoDH.cover)
  ])
theorem checked : BB6.Agent24Raw45ZipHybrid.check 10000 parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound 10000) parent :=
  BB6.Agent24Raw45ZipHybrid.sound 10000 parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound 10000 m := cover.sound
theorem parent_is_refinement :
    parent = refine BB6.Agent24Raw45D2AutoDA.root (1,true) (some ⟨true,false,2⟩) := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
#print axioms parent_is_refinement
end BB6.Agent24Raw45D1L1C
