import Raw34CompactPlan
import Raw34D1RDC1ZeroLEE0Code8
import Raw34D1RDC1ZeroLEE0Code9
import Raw34D1RDC1ZeroLEE0Code11
import Raw34D1RDC1ZeroLEE0Code12
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23Raw34D1RDC1ZeroLELive18
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
def parent : PartialMachine := table [21,0,22,0,11,6,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,0,22,0,11,6,16,23,a,0,0,0]
def rows : List (List Nat) := [
  [21,0,22,0,11,6,16,23,1,0,0,0],
  [21,0,22,0,11,6,16,23,2,0,0,0],
  [21,0,22,0,11,6,16,23,3,0,0,0],
  [21,0,22,0,11,6,16,23,4,0,0,0],
  [21,0,22,0,11,6,16,23,5,0,0,0],
  [21,0,22,0,11,6,16,23,6,0,0,0],
  [21,0,22,0,11,6,16,23,7,0,0,0],
  [21,0,22,0,11,6,16,23,8,0,0,0],
  [21,0,22,0,11,6,16,23,9,0,0,0],
  [21,0,22,0,11,6,16,23,10,0,0,0],
  [21,0,22,0,11,6,16,23,11,0,0,0],
  [21,0,22,0,11,6,16,23,12,0,0,0],
  [21,0,22,0,11,6,16,23,13,0,0,0],
  [21,0,22,0,11,6,16,23,14,0,0,0],
  [21,0,22,0,11,6,16,23,15,0,0,0],
  [21,0,22,0,11,6,16,23,16,0,0,0],
  [21,0,22,0,11,6,16,23,17,0,0,0],
  [21,0,22,0,11,6,16,23,18,0,0,0],
  [21,0,22,0,11,6,16,23,19,0,0,0],
  [21,0,22,0,11,6,16,23,20,0,0,0],
  [21,0,22,0,11,6,16,23,21,0,0,0],
  [21,0,22,0,11,6,16,23,22,0,0,0],
  [21,0,22,0,11,6,16,23,23,0,0,0],
  [21,0,22,0,11,6,16,23,24,0,0,0],
  [21,0,22,0,11,6,16,23,25,0,0,0]
]
def nodes : Array (PlanNode CompactCert) := #[
  .split (4,false) [1,2,8,14,20,3,9,15,21,4,10,16,22,5,11,17,23,6,12,18,24,7,13,19,25],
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
def remaining : List Nat := [2,3,4,5,6,7,13,14,15,16,17,18,19,20,21,23,24,25]
theorem live_count : remaining.length = 18 := by decide
def lift {A B : Nat} {p : PartialMachine} (h : A ≤ B)
    (c : Cover (WeightedBound A) p) : Cover (WeightedBound B) p :=
  .leaf p (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) h)
theorem checked : checkWith nodes rows (compactCheck 400) 2 0 parent = true := by decide +kernel
theorem cover_from_live18 (B : Nat) (hB : 400 ≤ B)
    (h : ∀ a ∈ remaining, Cover (WeightedBound B) (child a)) :
    Cover (WeightedBound B) parent := by
  apply checkWith_sound nodes rows (compactCheck 400)
    (fun p c hc => lift hB (compactCheck_sound 400 p c hc)) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lift hB (compactCheck_sound 400 (child 1) (.basic (.halt 8)) (by decide +kernel))
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact h 7 (by decide)
  · exact lift hB BB6.Agent23Raw34D1RDC1ZeroLEE0Code8.cover
  · exact lift hB BB6.Agent23Raw34D1RDC1ZeroLEE0Code9.cover
  · exact lift hB (compactCheck_sound 400 (child 10) (.basic (.side 4 5 true 2)) (by decide +kernel))
  · exact lift hB BB6.Agent23Raw34D1RDC1ZeroLEE0Code11.cover
  · exact lift hB BB6.Agent23Raw34D1RDC1ZeroLEE0Code12.cover
  · exact h 13 (by decide)
  · exact h 14 (by decide)
  · exact h 15 (by decide)
  · exact h 16 (by decide)
  · exact h 17 (by decide)
  · exact h 18 (by decide)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact h 21 (by decide)
  · exact lift hB (compactCheck_sound 400 (child 22) (.basic (.side 4 5 true 2)) (by decide +kernel))
  · exact h 23 (by decide)
  · exact h 24 (by decide)
  · exact h 25 (by decide)
#print axioms cover_from_live18
end BB6.Agent23Raw34D1RDC1ZeroLELive18
