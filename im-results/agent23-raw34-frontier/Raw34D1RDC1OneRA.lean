import Raw34CompactPlan
import WeightedSymmetry
import Raw34D1RDC1OneRAA1Code3
import Raw34D1RDC1OneRAA1Code6
import Raw34D1RDC1OneRAA1Code12
import Raw34D1RDC1OneRAA1Code14
import Raw34D1RDC1OneRAA1Code15
import Raw34D1RDC1OneRAA1Code18
import Raw34D1RDC1OneRAA1Code24
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23Raw34D1RDC1OneRA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry
def ef : StatePerm := swapStates (4 : Fin 6) 5
def parent : PartialMachine := table [21,0,22,0,11,20,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,a,22,0,11,20,16,23,0,0,0,0]
def rows : List (List Nat) := [
  [21,1,22,0,11,20,16,23,0,0,0,0],
  [21,2,22,0,11,20,16,23,0,0,0,0],
  [21,3,22,0,11,20,16,23,0,0,0,0],
  [21,4,22,0,11,20,16,23,0,0,0,0],
  [21,5,22,0,11,20,16,23,0,0,0,0],
  [21,6,22,0,11,20,16,23,0,0,0,0],
  [21,7,22,0,11,20,16,23,0,0,0,0],
  [21,8,22,0,11,20,16,23,0,0,0,0],
  [21,9,22,0,11,20,16,23,0,0,0,0],
  [21,10,22,0,11,20,16,23,0,0,0,0],
  [21,11,22,0,11,20,16,23,0,0,0,0],
  [21,12,22,0,11,20,16,23,0,0,0,0],
  [21,13,22,0,11,20,16,23,0,0,0,0],
  [21,14,22,0,11,20,16,23,0,0,0,0],
  [21,15,22,0,11,20,16,23,0,0,0,0],
  [21,16,22,0,11,20,16,23,0,0,0,0],
  [21,17,22,0,11,20,16,23,0,0,0,0],
  [21,18,22,0,11,20,16,23,0,0,0,0],
  [21,19,22,0,11,20,16,23,0,0,0,0],
  [21,20,22,0,11,20,16,23,0,0,0,0],
  [21,21,22,0,11,20,16,23,0,0,0,0],
  [21,22,22,0,11,20,16,23,0,0,0,0],
  [21,23,22,0,11,20,16,23,0,0,0,0],
  [21,24,22,0,11,20,16,23,0,0,0,0],
  [21,25,22,0,11,20,16,23,0,0,0,0]
]
def nodes : Array (PlanNode CompactCert) := #[
  .split (0,true) [1,2,8,14,20,3,9,15,21,4,10,16,22,5,11,17,23,6,12,18,24,7,13,19,25],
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
theorem checked : checkWith nodes rows (compactCheck 3400) 2 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 3400) parent := by
  apply checkWith_sound nodes rows (compactCheck 3400) (compactCheck_sound 3400) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact compactCheck_sound 3400 (child 1) (.basic (.halt 8)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 2) (.basic (.side 0 10 true 0)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code3.cover
  · exact compactCheck_sound 3400 (child 4) (.basic (.side 0 10 true 0)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 5) (.basic (.side 5 4 true 3)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code6.cover
  · have he : renamePartial ef (child 7) = child 6 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 3400 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRAA1Code6.cover.sound)
  · exact compactCheck_sound 3400 (child 8) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 9) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 10) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 11) (.basic (.side 3 6 true 2)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code12.cover
  · have he : renamePartial ef (child 13) = child 12 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 3400 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRAA1Code12.cover.sound)
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code14.cover
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code15.cover
  · exact compactCheck_sound 3400 (child 16) (.basic (.side 7 2 true 3)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 17) (.basic (.side 5 5 true 3)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code18.cover
  · have he : renamePartial ef (child 19) = child 18 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 3400 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRAA1Code18.cover.sound)
  · exact compactCheck_sound 3400 (child 20) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 21) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 22) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 3400 (child 23) (.basic (.side 6 3 true 3)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRAA1Code24.cover
  · have he : renamePartial ef (child 25) = child 24 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 3400 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRAA1Code24.cover.sound)
#print axioms cover
end BB6.Agent23Raw34D1RDC1OneRA
