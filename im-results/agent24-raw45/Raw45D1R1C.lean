import Raw45SwapWeighted
import Raw45D2AutoAA
import Raw45D2AutoAB
import Raw45D2AutoAC
import Raw45D2AutoAD
import Raw45D2AutoAE
import Raw45D2AutoAF
import Raw45M6Growth
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D1R1C
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

def parent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,2⟩)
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

theorem liftB : Cover (WeightedBound 10000) BB6.Agent24Raw45D2AutoB.parent :=
  .leaf _ (by
    intro m hm k d hk hd
    have hb := BB6.Agent24Raw45D2AutoB.cover.sound m hm k d hk hd
    omega)

/-- Literal 25-way split at the first C1 query, including all E/F conjugates. -/
def tree : Hybrid 10000 :=
  .split 7 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoAA.parent BB6.Agent24Raw45D2AutoAA.cover,
    .closed (.cycle 2 7 true (1)),
    .closed (.cycle 12 1 false (0)),
    .closed (.cycle 1 8 true (1)),
    .covered BB6.Agent24Raw45D2AutoAB.parent BB6.Agent24Raw45D2AutoAB.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoAB.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoAB.cover),
    .closed (.cycle 0 8 true (0)),
    .closed (.cycle 1 7 true (1)),
    .closed (.proven BB6.Agent24Raw45M6.table BB6.Agent24Raw45M6.never),
    .closed (.cycle 3 5 true (1)),
    .covered BB6.Agent24Raw45D2AutoAC.parent BB6.Agent24Raw45D2AutoAC.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoAC.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoAC.cover),
    .covered BB6.Agent24Raw45D2AutoAD.parent BB6.Agent24Raw45D2AutoAD.cover,
    .closed (.cycle 6 2 true (2)),
    .closed (.cycle 8 6 true (-1)),
    .closed (.cycle 2 8 true (1)),
    .covered BB6.Agent24Raw45D2AutoAE.parent BB6.Agent24Raw45D2AutoAE.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoAE.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoAE.cover),
    .closed (.cycle 0 8 true (0)),
    .closed (.cycle 1 7 true (1)),
    .closed (.cycle 2 6 true (1)),
    .closed (.cycle 2 9 true (1)),
    .covered BB6.Agent24Raw45D2AutoAF.parent BB6.Agent24Raw45D2AutoAF.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoAF.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoAF.cover)
  ])
theorem checked : BB6.Agent24Raw45ZipHybrid.check 10000 parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound 10000) parent :=
  BB6.Agent24Raw45ZipHybrid.sound 10000 parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound 10000 m := cover.sound
theorem parent_is_refinement :
    parent = refine BB6.Agent24Raw45D2AutoAA.root (1,true) (some ⟨true,true,2⟩) := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
#print axioms parent_is_refinement
end BB6.Agent24Raw45D1R1C
