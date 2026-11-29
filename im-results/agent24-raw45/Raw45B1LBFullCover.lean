import Raw45ZipHybrid
import Raw45D2AutoT
import Raw45D2AutoU
import Raw45D2AutoV
import Raw45D2AutoW
import Raw45D2AutoX
import Raw45D2AutoY
import Raw45D2AutoZ
import Raw45D2AutoAA
import Raw45D2AutoAB
import Raw45D2AutoAC
import Raw45D2AutoAD

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45B1LBFullCover
open BB6Coverage BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent13BlankDelay
open BB6.Agent24Raw45ZipHybrid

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

theorem first_query : zipQueryOK 1000 raw45 6 (1,true) = true := by decide +kernel
theorem second_query : zipQueryOK 1000 parent 10 (2,true) = true := by decide +kernel
theorem parent_is_refinement :
    parent = refine raw45 (1,true) (some ⟨true,false,1⟩) := rfl

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/--
At C1, the nine closed branches are translated cycles (the exact witnesses
are also recorded in Raw45Depth2CyclesB, p47--p55).  The other eleven
TNF-allowed branches are complete five-hole Covers.  The four moves into F
are excluded by the next-state first-use cutoff; byHybridMove's default
last-hole audit handles those branches.
-/
def tree : Hybrid 1000 :=
  .split 10 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoT.parent BB6.Agent24Raw45D2AutoT.cover, -- 0LA
    .closed (.cycle 8 3 false (0)), -- 0LB
    .closed (.cycle 13 1 false (-1)), -- 0LC
    .covered BB6.Agent24Raw45D2AutoZ.parent BB6.Agent24Raw45D2AutoZ.cover, -- 0LD
    .covered BB6.Agent24Raw45D2AutoAA.parent BB6.Agent24Raw45D2AutoAA.cover, -- 0LE
    .closed (.last 0 (0,false)), -- 0LF: not TNF
    .covered BB6.Agent24Raw45D2AutoV.parent BB6.Agent24Raw45D2AutoV.cover, -- 0RA
    .closed (.cycle 11 15 true (0)), -- 0RB
    .covered BB6.Agent24Raw45D2AutoX.parent BB6.Agent24Raw45D2AutoX.cover, -- 0RC
    .closed (.cycle 1 21 true (-1)), -- 0RD
    .covered BB6.Agent24Raw45D2AutoAC.parent BB6.Agent24Raw45D2AutoAC.cover, -- 0RE
    .closed (.last 0 (0,false)), -- 0RF: not TNF
    .covered BB6.Agent24Raw45D2AutoU.parent BB6.Agent24Raw45D2AutoU.cover, -- 1LA
    .closed (.cycle 8 3 false (0)), -- 1LB
    .closed (.cycle 7 7 false (1)), -- 1LC
    .closed (.cycle 7 5 false (1)), -- 1LD
    .covered BB6.Agent24Raw45D2AutoAB.parent BB6.Agent24Raw45D2AutoAB.cover, -- 1LE
    .closed (.last 0 (0,false)), -- 1LF: not TNF
    .covered BB6.Agent24Raw45D2AutoW.parent BB6.Agent24Raw45D2AutoW.cover, -- 1RA
    .closed (.cycle 6 5 false (2)), -- 1RB
    .covered BB6.Agent24Raw45D2AutoY.parent BB6.Agent24Raw45D2AutoY.cover, -- 1RC
    .closed (.cycle 6 7 false (2)), -- 1RD
    .covered BB6.Agent24Raw45D2AutoAD.parent BB6.Agent24Raw45D2AutoAD.cover -- 1RE
  ])

theorem checked : check 1000 parent tree = true := by decide +kernel

theorem cover : Cover (WeightedBound 1000) parent :=
  sound 1000 parent tree parent_root parent_nohalt checked

theorem all_completions_weighted :
    ∀ m, compatible parent m → WeightedBound 1000 m := cover.sound

#print axioms first_query
#print axioms second_query
#print axioms parent_is_refinement
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted

end BB6.Agent24Raw45B1LBFullCover
