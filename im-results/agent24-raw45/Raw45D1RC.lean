import Raw45SwapWeighted
import Raw45D2AutoI
import Raw45D2AutoJ
import Raw45D2AutoL
import Raw45D2AutoM
import NGramCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D1RC
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

def parent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,2⟩)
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

def ngParent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,true,2⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | _ => none

def ngC : BB6.Agent1NGram.Cert :=
  ⟨0,0xf,0xd,#[.leaf,.empty,(.branch (.branch .empty .leaf) .empty),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),(.branch .leaf (.branch .leaf .leaf)),(.branch .empty (.branch .leaf .leaf)),.empty,.empty,.empty,.empty]⟩
theorem ngOK : BB6.Agent1NGram.check ngParent ngC = true := by decide
theorem ngNever (m : Machine) (hm : compatible ngParent m) : NeverHalts m :=
  BB6.Agent1NGram.never ngParent ngC ngOK m hm

/-- Every literal completion of C1, including F-name symmetry, is consumed.
    The halt choice is checked by the first-hole rule at step 7. -/
def tree : Hybrid 10000 :=
  .split 7 (2,true) (byHybridMove [
    .closed (.cycle 0 8 true (0)),
    .closed (.cycle 1 7 true (1)),
    .closed (.cycle 2 6 true (1)),
    .closed (.cycle 1 22 true (1)),
    .covered BB6.Agent24Raw45D2AutoI.parent BB6.Agent24Raw45D2AutoI.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoI.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoI.cover),
    .closed (.cycle 0 8 true (0)),
    .closed (.cycle 1 7 true (1)),
    .closed (.proven ngParent ngNever),
    .closed (.cycle 1 14 true (1)),
    .covered BB6.Agent24Raw45D2AutoM.parent BB6.Agent24Raw45D2AutoM.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoM.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoM.cover),
    .closed (.cycle 6 12 true (2)),
    .closed (.cycle 6 4 true (2)),
    .closed (.cycle 1 9 true (1)),
    .closed (.cycle 4 4 true (1)),
    .covered BB6.Agent24Raw45D2AutoL.parent BB6.Agent24Raw45D2AutoL.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoL.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoL.cover),
    .closed (.cycle 0 8 true (0)),
    .closed (.cycle 1 7 true (1)),
    .closed (.cycle 2 6 true (1)),
    .closed (.cycle 1 18 true (1)),
    .covered BB6.Agent24Raw45D2AutoJ.parent BB6.Agent24Raw45D2AutoJ.cover,
    .covered (swapPartial BB6.Agent24Raw45D2AutoJ.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoJ.cover)
  ])
theorem checked : BB6.Agent24Raw45ZipHybrid.check 10000 parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound 10000) parent :=
  BB6.Agent24Raw45ZipHybrid.sound 10000 parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound 10000 m := cover.sound
theorem parent_is_refinement :
    parent = refine BB6.Agent24Raw45D2AutoI.root (1,true) (some ⟨false,true,2⟩) := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
#print axioms parent_is_refinement
end BB6.Agent24Raw45D1RC
