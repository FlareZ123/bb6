import Raw34D1RD_C1RB
import WeightedSymmetry

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDLive10
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry

def parent : PartialMachine := table [21,0,22,0,11,0,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,0,22,0,11,a,16,23,0,0,0,0]
def ef : StatePerm := swapStates (4 : Fin 6) 5

/-- One representative for each remaining C1 class after the complete
    C1=0RB theorem, direct finite certificates and E/F conjugacy. -/
def liveCodes : List Nat := [2,8,14,20,15,21,6,12,18,24]
theorem live_count : liveCodes.length = 10 := by decide
theorem live_nodup : liveCodes.Nodup := by decide

def lift {A B : Nat} {p : PartialMachine} (h : A ≤ B)
    (c : Cover (WeightedBound A) p) : Cover (WeightedBound B) p :=
  .leaf p (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) h)

def rows : List (List Nat) := [[21,0,22,0,11,1,16,23,0,0,0,0],[21,0,22,0,11,2,16,23,0,0,0,0],[21,0,22,0,11,8,16,23,0,0,0,0],[21,0,22,0,11,14,16,23,0,0,0,0],[21,0,22,0,11,20,16,23,0,0,0,0],[21,0,22,0,11,3,16,23,0,0,0,0],[21,0,22,0,11,9,16,23,0,0,0,0],[21,0,22,0,11,15,16,23,0,0,0,0],[21,0,22,0,11,21,16,23,0,0,0,0],[21,0,22,0,11,4,16,23,0,0,0,0],[21,0,22,0,11,10,16,23,0,0,0,0],[21,0,22,0,11,16,16,23,0,0,0,0],[21,0,22,0,11,22,16,23,0,0,0,0],[21,0,22,0,11,5,16,23,0,0,0,0],[21,0,22,0,11,11,16,23,0,0,0,0],[21,0,22,0,11,17,16,23,0,0,0,0],[21,0,22,0,11,23,16,23,0,0,0,0],[21,0,22,0,11,6,16,23,0,0,0,0],[21,0,22,0,11,12,16,23,0,0,0,0],[21,0,22,0,11,18,16,23,0,0,0,0],[21,0,22,0,11,24,16,23,0,0,0,0],[21,0,22,0,11,7,16,23,0,0,0,0],[21,0,22,0,11,13,16,23,0,0,0,0],[21,0,22,0,11,19,16,23,0,0,0,0],[21,0,22,0,11,25,16,23,0,0,0,0]]
def nodes : Array (PlanNode CompactCert) := #[
  .split (2,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
  .residual 0,
  .residual 1,
  .residual 2,
  .residual 3,
  .residual 4,
  .residual 5,
  .residual 6,
  .residual 7,
  .residual 8,
  .residual 9,
  .residual 10,
  .residual 11,
  .residual 12,
  .residual 13,
  .residual 14,
  .residual 15,
  .residual 16,
  .residual 17,
  .residual 18,
  .residual 19,
  .residual 20,
  .residual 21,
  .residual 22,
  .residual 23,
  .residual 24
]
theorem checked : checkWith nodes rows (compactCheck 431) 2 0 parent = true := by decide +kernel

/-- The full D1=1RD source parent follows from exactly ten explicitly
    named representative Covers at any common bound at least 431. -/
theorem cover_from_live (B : Nat) (hB : 431 ≤ B)
    (h : ∀ a ∈ liveCodes, Cover (WeightedBound B) (child a)) :
    Cover (WeightedBound B) parent := by
  apply checkWith_sound nodes rows (compactCheck 431)
    (fun p c hc => lift hB (compactCheck_sound 431 p c hc)) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lift hB (compactCheck_sound 431 (child 1) (.basic (.halt 7)) (by decide +kernel))
  · exact h 2 (by decide)
  · exact h 8 (by decide)
  · exact h 14 (by decide)
  · exact h 20 (by decide)
  · exact lift hB (compactCheck_sound 431 (child 3) (.basic (.side 4 5 true (2))) (by decide +kernel))
  · exact lift hB BB6.Agent23Raw34D1RD_C1RB.cover
  · exact h 15 (by decide)
  · exact h 21 (by decide)
  · exact lift hB (compactCheck_sound 431 (child 4) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 10) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 16) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 22) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 5) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 11) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 17) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact lift hB (compactCheck_sound 431 (child 23) (.basic (.closed 2 [2,3])) (by decide +kernel))
  · exact h 6 (by decide)
  · exact h 12 (by decide)
  · exact h 18 (by decide)
  · exact h 24 (by decide)
  · have he : renamePartial ef (child 7) = child 6 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport B ef (by decide) he (h 6 (by decide)).sound)
  · have he : renamePartial ef (child 13) = child 12 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport B ef (by decide) he (h 12 (by decide)).sound)
  · have he : renamePartial ef (child 19) = child 18 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport B ef (by decide) he (h 18 (by decide)).sound)
  · have he : renamePartial ef (child 25) = child 24 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport B ef (by decide) he (h 24 (by decide)).sound)
#print axioms live_count
#print axioms live_nodup
#print axioms cover_from_live
end BB6.Agent23Raw34D1RDLive10
