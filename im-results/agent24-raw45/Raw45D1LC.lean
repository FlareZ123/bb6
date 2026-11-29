import Raw45SwapWeighted
import Raw45D2AutoA
import Raw45D2AutoE
import Raw45D2AutoP
import Raw45D2AutoQ
import Raw45D2AutoR
import Raw45D2AutoS
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D1LC
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

def parent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,2⟩)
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

theorem liftA : Cover (WeightedBound 10000) BB6.Agent24Raw45D2AutoA.parent :=
  .leaf _ (by
    intro m hm k d hk hd
    have hb := BB6.Agent24Raw45D2AutoA.cover.sound m hm k d hk hd
    omega)

/-- Literal 25-way split at the first C1 query, including all E/F conjugates. -/
def tree : Hybrid 10000 :=
  .split 7 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoP.parent BB6.Agent24Raw45D2AutoP.cover,
    .closed (.cycle 10 1 false (0)),
    .closed (.cycle 10 1 false (0)),
    .closed (.cycle 1 11 true (0)),
    .covered BB6.Agent24Raw45D2AutoQ.parent BB6.Agent24Raw45D2AutoQ.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoQ.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoQ.cover),
    .closed (.cycle 0 11 true (0)),
    .closed (.cycle 1 9 true (1)),
    .closed (.cycle 1 9 true (1)),
    .closed (.cycle 13 1 false (1)),
    .covered BB6.Agent24Raw45D2AutoE.parent BB6.Agent24Raw45D2AutoE.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoE.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoE.cover),
    .covered BB6.Agent24Raw45D2AutoA.parent liftA,
    .closed (.cycle 10 1 false (0)),
    .closed (.cycle 1 17 true (-1)),
    .closed (.cycle 11 1 false (-1)),
    .covered BB6.Agent24Raw45D2AutoR.parent BB6.Agent24Raw45D2AutoR.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoR.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoR.cover),
    .closed (.cycle 0 11 true (0)),
    .closed (.cycle 1 9 true (1)),
    .closed (.cycle 1 9 true (1)),
    .closed (.cycle 4 4 true (1)),
    .covered BB6.Agent24Raw45D2AutoS.parent BB6.Agent24Raw45D2AutoS.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoS.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoS.cover)
  ])
theorem checked : BB6.Agent24Raw45ZipHybrid.check 10000 parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound 10000) parent :=
  BB6.Agent24Raw45ZipHybrid.sound 10000 parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound 10000 m := cover.sound
theorem parent_is_refinement :
    parent = refine BB6.Agent24Raw45D2AutoP.root (1,true) (some ⟨false,false,2⟩) := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
#print axioms parent_is_refinement
end BB6.Agent24Raw45D1LC
