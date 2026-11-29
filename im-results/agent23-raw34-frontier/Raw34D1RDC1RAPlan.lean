import Raw34CompactPlan
import Raw34TripleSweepGrowth
import WeightedSymmetry

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDC1RAPlan
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry

def ef : StatePerm := swapStates (4 : Fin 6) 5
def parent : PartialMachine := table [21,0,22,0,11,8,16,23,0,0,0,0]
def child (a : Nat) : PartialMachine := table [21,a,22,0,11,8,16,23,0,0,0,0]
def live : List Nat := [6,12,14,18,24]

def rows : List (List Nat) := [
  [21,1,22,0,11,8,16,23,0,0,0,0],
  [21,2,22,0,11,8,16,23,0,0,0,0],
  [21,3,22,0,11,8,16,23,0,0,0,0],
  [21,4,22,0,11,8,16,23,0,0,0,0],
  [21,5,22,0,11,8,16,23,0,0,0,0],
  [21,6,22,0,11,8,16,23,0,0,0,0],
  [21,7,22,0,11,8,16,23,0,0,0,0],
  [21,8,22,0,11,8,16,23,0,0,0,0],
  [21,9,22,0,11,8,16,23,0,0,0,0],
  [21,10,22,0,11,8,16,23,0,0,0,0],
  [21,11,22,0,11,8,16,23,0,0,0,0],
  [21,12,22,0,11,8,16,23,0,0,0,0],
  [21,13,22,0,11,8,16,23,0,0,0,0],
  [21,14,22,0,11,8,16,23,0,0,0,0],
  [21,15,22,0,11,8,16,23,0,0,0,0],
  [21,16,22,0,11,8,16,23,0,0,0,0],
  [21,17,22,0,11,8,16,23,0,0,0,0],
  [21,18,22,0,11,8,16,23,0,0,0,0],
  [21,19,22,0,11,8,16,23,0,0,0,0],
  [21,20,22,0,11,8,16,23,0,0,0,0],
  [21,21,22,0,11,8,16,23,0,0,0,0],
  [21,22,22,0,11,8,16,23,0,0,0,0],
  [21,23,22,0,11,8,16,23,0,0,0,0],
  [21,24,22,0,11,8,16,23,0,0,0,0],
  [21,25,22,0,11,8,16,23,0,0,0,0]
]
def nodes : Array (PlanNode CompactCert) := #[
  .split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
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

/-- Only five representative A1 children remain for the C1=0RA parent.
    The others are checked directly, by the previously accepted triple sweep,
    or by E/F symmetry. -/
theorem cover_from_live (h : ∀ a ∈ live, Cover (WeightedBound 431) (child a)) :
    Cover (WeightedBound 431) parent := by
  apply checkWith_sound nodes rows (compactCheck 431) (compactCheck_sound 431) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact compactCheck_sound 431 (child 1) (.basic (.halt 8)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 2) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 3) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 4) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 5) (.basic (.side 3 6 true 2)) (by decide +kernel)
  · exact h 6 (by decide)
  · have he : renamePartial ef (child 7) = child 6 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he (h 6 (by decide)).sound)
  · exact compactCheck_sound 431 (child 8) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 9) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 10) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 11) (.basic (.side 3 6 true 2)) (by decide +kernel)
  · exact h 12 (by decide)
  · have he : renamePartial ef (child 13) = child 12 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he (h 12 (by decide)).sound)
  · exact h 14 (by decide)
  · exact compactCheck_sound 431 (child 15) (.basic (.side 0 11 true 0)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 16) (.basic (.side 4 5 true 2)) (by decide +kernel)
  · have he : child 17 = BB6.Agent50Raw34TripleSweep.pA := sameTable_sound _ _ (by decide)
    exact .leaf _ (fun m hm => weighted_of_never 431 m
      (BB6.Agent50Raw34TripleSweep.A_never m (he ▸ hm)))
  · exact h 18 (by decide)
  · have he : renamePartial ef (child 19) = child 18 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he (h 18 (by decide)).sound)
  · exact compactCheck_sound 431 (child 20) (.basic (.side 0 9 true 0)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 21) (.basic (.side 1 8 true 1)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 22) (.basic (.side 2 7 true 2)) (by decide +kernel)
  · exact compactCheck_sound 431 (child 23) (.basic (.side 6 3 true 3)) (by decide +kernel)
  · exact h 24 (by decide)
  · have he : renamePartial ef (child 25) = child 24 := sameTable_sound _ _ (by decide)
    exact .leaf _ (weighted_cover_transport 431 ef (by decide) he (h 24 (by decide)).sound)
#print axioms cover_from_live
end BB6.Agent23Raw34D1RDC1RAPlan
