import Raw45ZipHybrid
import Raw45D2AutoA
import Raw45D2AutoE
import Raw45D2AutoP
import Raw45D2AutoQ
import Raw45D2AutoR
import Raw45D2AutoS

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45B1ZeroLCFullCover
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

/-- The complete six-hole child reached by B1 = 0LC. -/
def parent : PartialMachine := refine raw45 (1,true) (some ⟨false,false,2⟩)

theorem first_query : zipQueryOK 10000 raw45 6 (1,true) = true := by decide +kernel
theorem second_query : zipQueryOK 10000 parent 7 (2,true) = true := by decide +kernel
theorem parent_is_refinement :
    parent = refine raw45 (1,true) (some ⟨false,false,2⟩) := rfl

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- Lift a child Cover to the common parent bound. -/
theorem liftCover {a b : Nat} {p : PartialMachine} (hab : a ≤ b)
    (c : Cover (WeightedBound a) p) : Cover (WeightedBound b) p :=
  Cover.leaf p (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) hab)

/--
The fourteen cycle branches are the source-accepted p58--p71 witnesses in
Raw45Depth2CyclesB.  The other six TNF-allowed C1 branches are complete
five-hole Covers.  The four moves into F are excluded by the next-state
first-use cutoff; byHybridMove's default last-hole audit handles them.
-/
def tree : Hybrid 10000 :=
  .split 7 (2,true) (byHybridMove [
    .covered BB6.Agent24Raw45D2AutoP.parent BB6.Agent24Raw45D2AutoP.cover, -- 0LA
    .closed (.cycle 10 1 false (0)), -- 0LB
    .closed (.cycle 10 1 false (0)), -- 0LC
    .closed (.cycle 1 11 true (0)), -- 0LD
    .covered BB6.Agent24Raw45D2AutoQ.parent BB6.Agent24Raw45D2AutoQ.cover, -- 0LE
    .closed (.last 0 (0,false)), -- 0LF: not TNF
    .closed (.cycle 0 11 true (0)), -- 0RA
    .closed (.cycle 1 9 true (1)), -- 0RB
    .closed (.cycle 1 9 true (1)), -- 0RC
    .closed (.cycle 13 1 false (1)), -- 0RD
    .covered BB6.Agent24Raw45D2AutoE.parent BB6.Agent24Raw45D2AutoE.cover, -- 0RE
    .closed (.last 0 (0,false)), -- 0RF: not TNF
    .covered BB6.Agent24Raw45D2AutoA.parent (liftCover (by decide : 1000 ≤ 10000) BB6.Agent24Raw45D2AutoA.cover), -- 1LA
    .closed (.cycle 10 1 false (0)), -- 1LB
    .closed (.cycle 1 17 true (-1)), -- 1LC
    .closed (.cycle 11 1 false (-1)), -- 1LD
    .covered BB6.Agent24Raw45D2AutoR.parent BB6.Agent24Raw45D2AutoR.cover, -- 1LE
    .closed (.last 0 (0,false)), -- 1LF: not TNF
    .closed (.cycle 0 11 true (0)), -- 1RA
    .closed (.cycle 1 9 true (1)), -- 1RB
    .closed (.cycle 1 9 true (1)), -- 1RC
    .closed (.cycle 4 4 true (1)), -- 1RD
    .covered BB6.Agent24Raw45D2AutoS.parent BB6.Agent24Raw45D2AutoS.cover -- 1RE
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

end BB6.Agent24Raw45B1ZeroLCFullCover
