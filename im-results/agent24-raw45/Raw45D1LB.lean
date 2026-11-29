import Raw45SwapWeighted
import Raw45D2AutoLBT
import Raw45D2AutoLBU
import Raw45D2AutoLBV
import Raw45D2AutoLBW
import Raw45D2AutoLBX
import Raw45D2AutoLBY
import Raw45D2AutoLBZ
import Raw45D2AutoLBAA
import Raw45D2AutoLBAB
import Raw45D2AutoLBAC
import Raw45D2AutoLBAD

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45D1LB
open BB6Coverage BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent13BlankDelay
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

/-- The seven-hole Raw45 root used by the first-hole partition. -/
def raw45 : PartialMachine := fun s => match s.1.val,s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨true,true,1⟩)
  | _,_ => none

/-- The complete six-hole child reached by B1 = 1LB. -/
def parent : PartialMachine := refine raw45 (1,true) (some ⟨true,false,1⟩)

theorem first_query : zipQueryOK 10000 raw45 6 (1,true) = true := by decide +kernel
theorem second_query : zipQueryOK 10000 parent 10 (2,true) = true := by decide +kernel
theorem parent_is_refinement :
    parent = refine raw45 (1,true) (some ⟨true,false,1⟩) := rfl

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- Literal 25-way split at the first C1 query, with four E/F conjugates. -/
def tree : Hybrid 10000 :=
  .split 10 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoLBT.parent BB6.Agent24Raw45D2AutoLBT.cover, -- 0LA
    .closed (.cycle 8 3 false (0)), -- 0LB
    .closed (.cycle 13 1 false (-1)), -- 0LC
    .covered BB6.Agent24Raw45D2AutoLBZ.parent BB6.Agent24Raw45D2AutoLBZ.cover, -- 0LD
    .covered BB6.Agent24Raw45D2AutoLBAA.parent BB6.Agent24Raw45D2AutoLBAA.cover, -- 0LE
    .covered (swapPartial BB6.Agent24Raw45D2AutoLBAA.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoLBAA.cover), -- 0LF
    .covered BB6.Agent24Raw45D2AutoLBV.parent BB6.Agent24Raw45D2AutoLBV.cover, -- 0RA
    .closed (.cycle 11 15 true (0)), -- 0RB
    .covered BB6.Agent24Raw45D2AutoLBX.parent BB6.Agent24Raw45D2AutoLBX.cover, -- 0RC
    .closed (.cycle 1 21 true (-1)), -- 0RD
    .covered BB6.Agent24Raw45D2AutoLBAC.parent BB6.Agent24Raw45D2AutoLBAC.cover, -- 0RE
    .covered (swapPartial BB6.Agent24Raw45D2AutoLBAC.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoLBAC.cover), -- 0RF
    .covered BB6.Agent24Raw45D2AutoLBU.parent BB6.Agent24Raw45D2AutoLBU.cover, -- 1LA
    .closed (.cycle 8 3 false (0)), -- 1LB
    .closed (.cycle 7 7 false (1)), -- 1LC
    .closed (.cycle 7 5 false (1)), -- 1LD
    .covered BB6.Agent24Raw45D2AutoLBAB.parent BB6.Agent24Raw45D2AutoLBAB.cover, -- 1LE
    .covered (swapPartial BB6.Agent24Raw45D2AutoLBAB.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoLBAB.cover), -- 1LF
    .covered BB6.Agent24Raw45D2AutoLBW.parent BB6.Agent24Raw45D2AutoLBW.cover, -- 1RA
    .closed (.cycle 6 5 false (2)), -- 1RB
    .covered BB6.Agent24Raw45D2AutoLBY.parent BB6.Agent24Raw45D2AutoLBY.cover, -- 1RC
    .closed (.cycle 6 7 false (2)), -- 1RD
    .covered BB6.Agent24Raw45D2AutoLBAD.parent BB6.Agent24Raw45D2AutoLBAD.cover, -- 1RE
    .covered (swapPartial BB6.Agent24Raw45D2AutoLBAD.parent) (swapCover (by decide) BB6.Agent24Raw45D2AutoLBAD.cover) -- 1RF
  ])

theorem checked : check 10000 parent tree = true := by decide +kernel

theorem cover : Cover (WeightedBound 10000) parent :=
  sound 10000 parent tree parent_root parent_nohalt checked

theorem all_completions_weighted :
    ∀ m, compatible parent m → WeightedBound 10000 m := cover.sound

#print axioms first_query
#print axioms second_query
#print axioms parent_is_refinement
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted

end BB6.Agent24Raw45D1LB
