import Raw45SwapWeighted
import Raw45D2AutoB
import Raw45D2AutoF
import Raw45D2AutoT
import Raw45D2AutoU
import Raw45D2AutoV
import Raw45D2AutoW
import Raw45M1Growth
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D1LD
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

def parent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,3⟩)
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
  .split 9 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoB.parent liftB,
    .closed (.cycle 1 11 true (1)),
    .closed (.cycle 14 1 false (0)),
    .closed (.cycle 1 10 true (1)),
    .covered BB6.Agent24Raw45D2AutoF.parent BB6.Agent24Raw45D2AutoF.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoF.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoF.cover),
    .closed (.cycle 0 10 true (0)),
    .closed (.cycle 1 9 true (1)),
    .closed (.proven BB6.Agent24Raw45M1.table BB6.Agent24Raw45M1.never),
    .closed (.cycle 3 7 true (1)),
    .covered BB6.Agent24Raw45D2AutoT.parent BB6.Agent24Raw45D2AutoT.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoT.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoT.cover),
    .covered BB6.Agent24Raw45D2AutoU.parent BB6.Agent24Raw45D2AutoU.cover,
    .closed (.cycle 6 4 true (1)),
    .closed (.cycle 10 8 true (-1)),
    .closed (.cycle 1 12 true (1)),
    .covered BB6.Agent24Raw45D2AutoV.parent BB6.Agent24Raw45D2AutoV.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoV.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoV.cover),
    .closed (.cycle 0 10 true (0)),
    .closed (.cycle 1 9 true (1)),
    .closed (.cycle 2 8 true (1)),
    .closed (.cycle 1 13 true (1)),
    .covered BB6.Agent24Raw45D2AutoW.parent BB6.Agent24Raw45D2AutoW.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoW.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoW.cover)
  ])
theorem checked : BB6.Agent24Raw45ZipHybrid.check 10000 parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound 10000) parent :=
  BB6.Agent24Raw45ZipHybrid.sound 10000 parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound 10000 m := cover.sound
theorem parent_is_refinement :
    parent = refine BB6.Agent24Raw45D2AutoT.root (1,true) (some ⟨false,false,3⟩) := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
#print axioms parent_is_refinement
end BB6.Agent24Raw45D1LD
