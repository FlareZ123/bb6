import Raw34D1RDC1RBB1_6
import Raw34D1RDC1RBB1_12
import Raw34D1RDC1RBB1_14
import Raw34D1RDC1RBB1_18
import Raw34D1RDC1RBB1_24
import WeightedSymmetry
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23Raw34D1RD_C1RB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry
def ef : StatePerm := swapStates (4 : Fin 6) 5
def parent : PartialMachine := table [21,0,22,0,11,9,16,23,0,0,0,0]
def child0 : PartialMachine := table [21,0,22,1,11,9,16,23,0,0,0,0]
theorem child0_cover : Cover (WeightedBound 431) child0 := by
  exact compactCheck_sound 431 child0 (.basic (.halt 8)) (by decide +kernel)
def child1 : PartialMachine := table [21,0,22,2,11,9,16,23,0,0,0,0]
theorem child1_cover : Cover (WeightedBound 431) child1 := by
  exact compactCheck_sound 431 child1 (.basic (.side 0 9 true (0))) (by decide +kernel)
def child2 : PartialMachine := table [21,0,22,8,11,9,16,23,0,0,0,0]
theorem child2_cover : Cover (WeightedBound 431) child2 := by
  exact compactCheck_sound 431 child2 (.basic (.side 0 9 true (0))) (by decide +kernel)
def child3 : PartialMachine := table [21,0,22,14,11,9,16,23,0,0,0,0]
theorem child3_cover : Cover (WeightedBound 431) child3 := by
  exact BB6.Agent23Raw34D1RDC1RBB1_14.cover
def child4 : PartialMachine := table [21,0,22,20,11,9,16,23,0,0,0,0]
theorem child4_cover : Cover (WeightedBound 431) child4 := by
  exact compactCheck_sound 431 child4 (.basic (.side 0 9 true (0))) (by decide +kernel)
def child5 : PartialMachine := table [21,0,22,3,11,9,16,23,0,0,0,0]
theorem child5_cover : Cover (WeightedBound 431) child5 := by
  exact compactCheck_sound 431 child5 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child6 : PartialMachine := table [21,0,22,9,11,9,16,23,0,0,0,0]
theorem child6_cover : Cover (WeightedBound 431) child6 := by
  exact compactCheck_sound 431 child6 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child7 : PartialMachine := table [21,0,22,15,11,9,16,23,0,0,0,0]
theorem child7_cover : Cover (WeightedBound 431) child7 := by
  exact compactCheck_sound 431 child7 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child8 : PartialMachine := table [21,0,22,21,11,9,16,23,0,0,0,0]
theorem child8_cover : Cover (WeightedBound 431) child8 := by
  exact compactCheck_sound 431 child8 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child9 : PartialMachine := table [21,0,22,4,11,9,16,23,0,0,0,0]
theorem child9_cover : Cover (WeightedBound 431) child9 := by
  exact compactCheck_sound 431 child9 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child10 : PartialMachine := table [21,0,22,10,11,9,16,23,0,0,0,0]
theorem child10_cover : Cover (WeightedBound 431) child10 := by
  exact compactCheck_sound 431 child10 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child11 : PartialMachine := table [21,0,22,16,11,9,16,23,0,0,0,0]
theorem child11_cover : Cover (WeightedBound 431) child11 := by
  exact compactCheck_sound 431 child11 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child12 : PartialMachine := table [21,0,22,22,11,9,16,23,0,0,0,0]
theorem child12_cover : Cover (WeightedBound 431) child12 := by
  exact compactCheck_sound 431 child12 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child13 : PartialMachine := table [21,0,22,5,11,9,16,23,0,0,0,0]
theorem child13_cover : Cover (WeightedBound 431) child13 := by
  exact compactCheck_sound 431 child13 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child14 : PartialMachine := table [21,0,22,11,11,9,16,23,0,0,0,0]
theorem child14_cover : Cover (WeightedBound 431) child14 := by
  exact compactCheck_sound 431 child14 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child15 : PartialMachine := table [21,0,22,17,11,9,16,23,0,0,0,0]
theorem child15_cover : Cover (WeightedBound 431) child15 := by
  exact compactCheck_sound 431 child15 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child16 : PartialMachine := table [21,0,22,23,11,9,16,23,0,0,0,0]
theorem child16_cover : Cover (WeightedBound 431) child16 := by
  exact compactCheck_sound 431 child16 (.basic (.closed 1 [1,2,3])) (by decide +kernel)
def child17 : PartialMachine := table [21,0,22,6,11,9,16,23,0,0,0,0]
theorem child17_cover : Cover (WeightedBound 431) child17 := by
  exact BB6.Agent23Raw34D1RDC1RBB1_6.cover
def child18 : PartialMachine := table [21,0,22,12,11,9,16,23,0,0,0,0]
theorem child18_cover : Cover (WeightedBound 431) child18 := by
  exact BB6.Agent23Raw34D1RDC1RBB1_12.cover
def child19 : PartialMachine := table [21,0,22,18,11,9,16,23,0,0,0,0]
theorem child19_cover : Cover (WeightedBound 431) child19 := by
  exact BB6.Agent23Raw34D1RDC1RBB1_18.cover
def child20 : PartialMachine := table [21,0,22,24,11,9,16,23,0,0,0,0]
theorem child20_cover : Cover (WeightedBound 431) child20 := by
  exact BB6.Agent23Raw34D1RDC1RBB1_24.cover
def child21 : PartialMachine := table [21,0,22,7,11,9,16,23,0,0,0,0]
theorem child21_cover : Cover (WeightedBound 431) child21 := by
  have h : renamePartial ef child21 = BB6.Agent23Raw34D1RDC1RBB1_6.parent := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 431 ef (by decide) h BB6.Agent23Raw34D1RDC1RBB1_6.cover.sound)
def child22 : PartialMachine := table [21,0,22,13,11,9,16,23,0,0,0,0]
theorem child22_cover : Cover (WeightedBound 431) child22 := by
  have h : renamePartial ef child22 = BB6.Agent23Raw34D1RDC1RBB1_12.parent := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 431 ef (by decide) h BB6.Agent23Raw34D1RDC1RBB1_12.cover.sound)
def child23 : PartialMachine := table [21,0,22,19,11,9,16,23,0,0,0,0]
theorem child23_cover : Cover (WeightedBound 431) child23 := by
  have h : renamePartial ef child23 = BB6.Agent23Raw34D1RDC1RBB1_18.parent := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 431 ef (by decide) h BB6.Agent23Raw34D1RDC1RBB1_18.cover.sound)
def child24 : PartialMachine := table [21,0,22,25,11,9,16,23,0,0,0,0]
theorem child24_cover : Cover (WeightedBound 431) child24 := by
  have h : renamePartial ef child24 = BB6.Agent23Raw34D1RDC1RBB1_24.parent := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 431 ef (by decide) h BB6.Agent23Raw34D1RDC1RBB1_24.cover.sound)
def rows : List (List Nat) := [[21,0,22,1,11,9,16,23,0,0,0,0],[21,0,22,2,11,9,16,23,0,0,0,0],[21,0,22,8,11,9,16,23,0,0,0,0],[21,0,22,14,11,9,16,23,0,0,0,0],[21,0,22,20,11,9,16,23,0,0,0,0],[21,0,22,3,11,9,16,23,0,0,0,0],[21,0,22,9,11,9,16,23,0,0,0,0],[21,0,22,15,11,9,16,23,0,0,0,0],[21,0,22,21,11,9,16,23,0,0,0,0],[21,0,22,4,11,9,16,23,0,0,0,0],[21,0,22,10,11,9,16,23,0,0,0,0],[21,0,22,16,11,9,16,23,0,0,0,0],[21,0,22,22,11,9,16,23,0,0,0,0],[21,0,22,5,11,9,16,23,0,0,0,0],[21,0,22,11,11,9,16,23,0,0,0,0],[21,0,22,17,11,9,16,23,0,0,0,0],[21,0,22,23,11,9,16,23,0,0,0,0],[21,0,22,6,11,9,16,23,0,0,0,0],[21,0,22,12,11,9,16,23,0,0,0,0],[21,0,22,18,11,9,16,23,0,0,0,0],[21,0,22,24,11,9,16,23,0,0,0,0],[21,0,22,7,11,9,16,23,0,0,0,0],[21,0,22,13,11,9,16,23,0,0,0,0],[21,0,22,19,11,9,16,23,0,0,0,0],[21,0,22,25,11,9,16,23,0,0,0,0]]
def nodes : Array (PlanNode CompactCert) := #[
  .split (1,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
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
  · exact child0_cover
  · exact child1_cover
  · exact child2_cover
  · exact child3_cover
  · exact child4_cover
  · exact child5_cover
  · exact child6_cover
  · exact child7_cover
  · exact child8_cover
  · exact child9_cover
  · exact child10_cover
  · exact child11_cover
  · exact child12_cover
  · exact child13_cover
  · exact child14_cover
  · exact child15_cover
  · exact child16_cover
  · exact child17_cover
  · exact child18_cover
  · exact child19_cover
  · exact child20_cover
  · exact child21_cover
  · exact child22_cover
  · exact child23_cover
  · exact child24_cover
#print axioms cover
end BB6.Agent23Raw34D1RD_C1RB
