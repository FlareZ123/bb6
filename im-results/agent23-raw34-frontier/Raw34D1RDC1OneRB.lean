import Raw34CompactPlan
import WeightedSymmetry
import Raw34D1RDC1OneRBB1Code2
import Raw34D1RDC1OneRBB1Code6
import Raw34D1RDC1OneRBB1Code12
import Raw34D1RDC1OneRBB1Code14
import Raw34D1RDC1OneRBB1Code18
import Raw34D1RDC1OneRBB1Code24
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23Raw34D1RDC1OneRB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry
def ef : StatePerm := swapStates (4 : Fin 6) 5
def parent : PartialMachine := table [21,0,22,0,11,21,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,0,22,a,11,21,16,23,0,0,0,0]
def rows : List (List Nat) := [
  [21,0,22,1,11,21,16,23,0,0,0,0],
  [21,0,22,2,11,21,16,23,0,0,0,0],
  [21,0,22,3,11,21,16,23,0,0,0,0],
  [21,0,22,4,11,21,16,23,0,0,0,0],
  [21,0,22,5,11,21,16,23,0,0,0,0],
  [21,0,22,6,11,21,16,23,0,0,0,0],
  [21,0,22,7,11,21,16,23,0,0,0,0],
  [21,0,22,8,11,21,16,23,0,0,0,0],
  [21,0,22,9,11,21,16,23,0,0,0,0],
  [21,0,22,10,11,21,16,23,0,0,0,0],
  [21,0,22,11,11,21,16,23,0,0,0,0],
  [21,0,22,12,11,21,16,23,0,0,0,0],
  [21,0,22,13,11,21,16,23,0,0,0,0],
  [21,0,22,14,11,21,16,23,0,0,0,0],
  [21,0,22,15,11,21,16,23,0,0,0,0],
  [21,0,22,16,11,21,16,23,0,0,0,0],
  [21,0,22,17,11,21,16,23,0,0,0,0],
  [21,0,22,18,11,21,16,23,0,0,0,0],
  [21,0,22,19,11,21,16,23,0,0,0,0],
  [21,0,22,20,11,21,16,23,0,0,0,0],
  [21,0,22,21,11,21,16,23,0,0,0,0],
  [21,0,22,22,11,21,16,23,0,0,0,0],
  [21,0,22,23,11,21,16,23,0,0,0,0],
  [21,0,22,24,11,21,16,23,0,0,0,0],
  [21,0,22,25,11,21,16,23,0,0,0,0]
]
def nodes : Array (PlanNode CompactCert) := #[
  .split (1,true) [1,2,8,14,20,3,9,15,21,4,10,16,22,5,11,17,23,6,12,18,24,7,13,19,25],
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
theorem cover : Cover (WeightedBound 431) parent := by
  apply checkWith_sound nodes rows (compactCheck 431) (compactCheck_sound 431) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact compactCheck_sound 431 (child 1) (.basic (.halt 8)) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRBB1Code2.cover
  · exact compactCheck_sound 431 (child 3) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 4) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 5) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRBB1Code6.cover
  · have he : renamePartial ef (child 7) = child 6 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRBB1Code6.cover.sound)
  · exact compactCheck_sound 431 (child 8) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 9) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 10) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 11) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRBB1Code12.cover
  · have he : renamePartial ef (child 13) = child 12 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRBB1Code12.cover.sound)
  · exact BB6.Agent23Raw34D1RDC1OneRBB1Code14.cover
  · exact compactCheck_sound 431 (child 15) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 16) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 17) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRBB1Code18.cover
  · have he : renamePartial ef (child 19) = child 18 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRBB1Code18.cover.sound)
  · exact compactCheck_sound 431 (child 20) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 21) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 22) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact compactCheck_sound 431 (child 23) (.basic (.closed 1 [1,2,3])) (by decide +kernel)
  · exact BB6.Agent23Raw34D1RDC1OneRBB1Code24.cover
  · have he : renamePartial ef (child 25) = child 24 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he BB6.Agent23Raw34D1RDC1OneRBB1Code24.cover.sound)
#print axioms cover
end BB6.Agent23Raw34D1RDC1OneRB
