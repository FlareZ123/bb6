import Raw34D1RDC1LBB1Code12Core
import Raw34D1RDC1LBB1Code12C22C19G0
import Raw34D1RDC1LBB1Code12C22C19G1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19
def codes : List Nat := [21,0,22,12,11,15,16,23,0,13,0,18]
def parent : PartialMachine := table codes
def rows : List (List Nat) := [BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C0.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C1.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C2.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C3.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C4.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C5.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C6.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C7.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C8.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C9.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C10.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C11.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C12.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C13.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C14.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C15.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C16.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C17.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C18.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C19.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C20.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C21.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C22.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C23.codes, BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C24.codes]
def nodes : Array (PlanNode CompactCert) := #[
  .split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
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
  .residual 24]
theorem checked : checkWith nodes rows (compactCheck 431) 2 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent := by
  apply checkWith_sound nodes rows (compactCheck 431) (compactCheck_sound 431) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C0.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C1.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C2.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C3.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C4.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C5.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C6.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C7.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C8.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C9.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C10.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C11.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C12.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C13.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C14.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C15.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C16.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C17.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C18.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C19.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C20.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C21.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C22.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C23.cover
  · exact BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19.C24.cover
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C22.C19
