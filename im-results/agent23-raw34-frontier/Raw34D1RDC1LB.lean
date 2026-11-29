import Raw34CompactPlan
import Raw34D1RDC1LBB1RA
import Raw34D1RDC1LBB1Code2
import Raw34D1RDC1LBB1Code6
import Raw34D1RDC1LBB1Code8
import Raw34D1RDC1LBB1Code12
import Raw34D1RDC1LBB1Code14
import Raw34D1RDC1LBB1Code18
import Raw34D1RDC1LBB1Code24
import WeightedSymmetry

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDC1LB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry

def ef : StatePerm := swapStates (4 : Fin 6) 5
def parent : PartialMachine := table [21,0,22,0,11,15,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,0,22,a,11,15,16,23,0,0,0,0]

def lift {A B : Nat} {p : PartialMachine} (h : A ≤ B)
    (c : Cover (WeightedBound A) p) : Cover (WeightedBound B) p :=
  .leaf p (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) h)

theorem child1_cover : Cover (WeightedBound 2000) (child 1) := by exact compactCheck_sound 2000 (child 1) (.basic (.halt 10)) (by decide +kernel)

theorem child2_cover : Cover (WeightedBound 2000) (child 2) := by exact lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code2.cover

theorem child3_cover : Cover (WeightedBound 2000) (child 3) := by exact compactCheck_sound 2000 (child 3) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child4_cover : Cover (WeightedBound 2000) (child 4) := by exact compactCheck_sound 2000 (child 4) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child5_cover : Cover (WeightedBound 2000) (child 5) := by exact compactCheck_sound 2000 (child 5) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child6_cover : Cover (WeightedBound 2000) (child 6) := by exact BB6.Agent23Raw34D1RDC1LBB1Code6.cover

theorem child7_cover : Cover (WeightedBound 2000) (child 7) := by
  have he : renamePartial ef (child 7) = child 6 := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 2000 ef (by decide) he
    BB6.Agent23Raw34D1RDC1LBB1Code6.cover.sound)

theorem child8_cover : Cover (WeightedBound 2000) (child 8) := by exact lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code8.cover

theorem child9_cover : Cover (WeightedBound 2000) (child 9) := by exact compactCheck_sound 2000 (child 9) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child10_cover : Cover (WeightedBound 2000) (child 10) := by exact compactCheck_sound 2000 (child 10) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child11_cover : Cover (WeightedBound 2000) (child 11) := by exact compactCheck_sound 2000 (child 11) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child12_cover : Cover (WeightedBound 2000) (child 12) := by exact lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code12.cover

theorem child13_cover : Cover (WeightedBound 2000) (child 13) := by
  have he : renamePartial ef (child 13) = child 12 := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 2000 ef (by decide) he
    (lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code12.cover).sound)

theorem child14_cover : Cover (WeightedBound 2000) (child 14) := by exact lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code14.cover

theorem child15_cover : Cover (WeightedBound 2000) (child 15) := by exact compactCheck_sound 2000 (child 15) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child16_cover : Cover (WeightedBound 2000) (child 16) := by exact compactCheck_sound 2000 (child 16) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child17_cover : Cover (WeightedBound 2000) (child 17) := by exact compactCheck_sound 2000 (child 17) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child18_cover : Cover (WeightedBound 2000) (child 18) := by exact BB6.Agent23Raw34D1RDC1LBB1Code18.cover

theorem child19_cover : Cover (WeightedBound 2000) (child 19) := by
  have he : renamePartial ef (child 19) = child 18 := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 2000 ef (by decide) he
    BB6.Agent23Raw34D1RDC1LBB1Code18.cover.sound)

theorem child20_cover : Cover (WeightedBound 2000) (child 20) := by exact lift (by decide : 278 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1RA.cover

theorem child21_cover : Cover (WeightedBound 2000) (child 21) := by exact compactCheck_sound 2000 (child 21) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child22_cover : Cover (WeightedBound 2000) (child 22) := by exact compactCheck_sound 2000 (child 22) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child23_cover : Cover (WeightedBound 2000) (child 23) := by exact compactCheck_sound 2000 (child 23) (.basic (.closed 1 [1,2,3])) (by decide +kernel)

theorem child24_cover : Cover (WeightedBound 2000) (child 24) := by exact lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code24.cover

theorem child25_cover : Cover (WeightedBound 2000) (child 25) := by
  have he : renamePartial ef (child 25) = child 24 := sameTable_sound _ _ (by decide)
  exact .leaf _ (weighted_cover_transport 2000 ef (by decide) he
    (lift (by decide : 431 ≤ 2000) BB6.Agent23Raw34D1RDC1LBB1Code24.cover).sound)

def rows : List (List Nat) := [
  [21,0,22,1,11,15,16,23,0,0,0,0],
  [21,0,22,2,11,15,16,23,0,0,0,0],
  [21,0,22,3,11,15,16,23,0,0,0,0],
  [21,0,22,4,11,15,16,23,0,0,0,0],
  [21,0,22,5,11,15,16,23,0,0,0,0],
  [21,0,22,6,11,15,16,23,0,0,0,0],
  [21,0,22,7,11,15,16,23,0,0,0,0],
  [21,0,22,8,11,15,16,23,0,0,0,0],
  [21,0,22,9,11,15,16,23,0,0,0,0],
  [21,0,22,10,11,15,16,23,0,0,0,0],
  [21,0,22,11,11,15,16,23,0,0,0,0],
  [21,0,22,12,11,15,16,23,0,0,0,0],
  [21,0,22,13,11,15,16,23,0,0,0,0],
  [21,0,22,14,11,15,16,23,0,0,0,0],
  [21,0,22,15,11,15,16,23,0,0,0,0],
  [21,0,22,16,11,15,16,23,0,0,0,0],
  [21,0,22,17,11,15,16,23,0,0,0,0],
  [21,0,22,18,11,15,16,23,0,0,0,0],
  [21,0,22,19,11,15,16,23,0,0,0,0],
  [21,0,22,20,11,15,16,23,0,0,0,0],
  [21,0,22,21,11,15,16,23,0,0,0,0],
  [21,0,22,22,11,15,16,23,0,0,0,0],
  [21,0,22,23,11,15,16,23,0,0,0,0],
  [21,0,22,24,11,15,16,23,0,0,0,0],
  [21,0,22,25,11,15,16,23,0,0,0,0]
]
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
theorem checked : checkWith nodes rows (compactCheck 2000) 2 0 parent = true := by decide +kernel

/-- Complete six-hole Cover for the D1=1RD, C1=1LB Raw34 cylinder. -/
theorem cover : Cover (WeightedBound 2000) parent := by
  apply checkWith_sound nodes rows (compactCheck 2000) (compactCheck_sound 2000) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact child25_cover
#print axioms cover
end BB6.Agent23Raw34D1RDC1LB
