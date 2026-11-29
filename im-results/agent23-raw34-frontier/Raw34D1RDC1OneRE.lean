import Raw34CompactPlan
import Raw34D1RDC1OneREE1Code2
import Raw34D1RDC1OneREE1Code3
import Raw34D1RDC1OneREE1Code4
import Raw34D1RDC1OneREE1Code6
import Raw34D1RDC1OneREE1Code7
import Raw34D1RDC1OneREE1Code12
import Raw34D1RDC1OneREE1Code13
import Raw34D1RDC1OneREE1Code14
import Raw34D1RDC1OneREE1Code15
import Raw34D1RDC1OneREE1Code18
import Raw34D1RDC1OneREE1Code19
import Raw34D1RDC1OneREE1Code24
import Raw34D1RDC1OneREE1Code25
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23Raw34D1RDC1OneRE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
def parent : PartialMachine := table [21,0,22,0,11,24,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,0,22,0,11,24,16,23,0,a,0,0]
def rows : List (List Nat) := [
  [21,0,22,0,11,24,16,23,0,1,0,0],
  [21,0,22,0,11,24,16,23,0,2,0,0],
  [21,0,22,0,11,24,16,23,0,3,0,0],
  [21,0,22,0,11,24,16,23,0,4,0,0],
  [21,0,22,0,11,24,16,23,0,5,0,0],
  [21,0,22,0,11,24,16,23,0,6,0,0],
  [21,0,22,0,11,24,16,23,0,7,0,0],
  [21,0,22,0,11,24,16,23,0,8,0,0],
  [21,0,22,0,11,24,16,23,0,9,0,0],
  [21,0,22,0,11,24,16,23,0,10,0,0],
  [21,0,22,0,11,24,16,23,0,11,0,0],
  [21,0,22,0,11,24,16,23,0,12,0,0],
  [21,0,22,0,11,24,16,23,0,13,0,0],
  [21,0,22,0,11,24,16,23,0,14,0,0],
  [21,0,22,0,11,24,16,23,0,15,0,0],
  [21,0,22,0,11,24,16,23,0,16,0,0],
  [21,0,22,0,11,24,16,23,0,17,0,0],
  [21,0,22,0,11,24,16,23,0,18,0,0],
  [21,0,22,0,11,24,16,23,0,19,0,0],
  [21,0,22,0,11,24,16,23,0,20,0,0],
  [21,0,22,0,11,24,16,23,0,21,0,0],
  [21,0,22,0,11,24,16,23,0,22,0,0],
  [21,0,22,0,11,24,16,23,0,23,0,0],
  [21,0,22,0,11,24,16,23,0,24,0,0],
  [21,0,22,0,11,24,16,23,0,25,0,0]
]
def nodes : Array (PlanNode CompactCert) := #[
  .split (4,true) [1,2,8,14,20,3,9,15,21,4,10,16,22,5,11,17,23,6,12,18,24,7,13,19,25],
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
theorem checked : checkWith nodes rows (compactCheck 1670) 2 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 1670) parent := by
  apply checkWith_sound nodes rows (compactCheck 1670) (compactCheck_sound 1670) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact compactCheck_sound 1670 (child 1) (.basic (.halt 8)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code2.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code3.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code4.cover
  · exact compactCheck_sound 1670 (child 5) (.basic (.side 5 4 true 3)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code6.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code7.cover
  · exact compactCheck_sound 1670 (child 8) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 9) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 10) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 11) (.basic (.side 3 6 true 2)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code12.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code13.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code14.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code15.cover
  · exact compactCheck_sound 1670 (child 16) (.basic (.side 7 2 true 3)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 17) (.basic (.side 5 5 true 3)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code18.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code19.cover
  · exact compactCheck_sound 1670 (child 20) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 21) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 22) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 1670 (child 23) (.basic (.side 6 3 true 3)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code24.cover
  · exact BB6.Agent23Raw34D1RDC1OneREE1Code25.cover
#print axioms cover
end BB6.Agent23Raw34D1RDC1OneRE
