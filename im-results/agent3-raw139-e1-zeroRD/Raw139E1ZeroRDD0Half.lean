import Raw139E1ZeroRDD0Split
import Raw139D0LF1Aggregate
import Raw139D0OneRFCover
import A3E1ZeroRDD0ZeroLACover
import A3E1ZeroRDD0OneRBCover
import A3E1ZeroRDD0ZeroRDCover
import A3E1ZeroRDD0ZeroLECover
import A3E1ZeroRDD0ZeroRECover
import A3E1ZeroRDD0ZeroRFCover

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1ZeroRDD0Half
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent3Raw139E1ZeroRDD0Split BB6.Agent3Raw139D0OneLFTarget

def residual : List (Fin 24) := [1, 2, 3, 4, 5, 6, 9, 11, 18, 19, 20]
theorem residual_count : residual.length = 11 := by decide

theorem residual_nodup : residual.Nodup := by decide

theorem accepted0 : Cover (WeightedBound largeBound) (child 0) := by
  have he : child 0 = BB6.Agent3Raw139E1ZeroRDD0ZeroLA.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 4653 ≤ finiteBound by decide) finite_le_large) BB6.Agent3Raw139E1ZeroRDD0ZeroLA.weighted

theorem accepted7 : Cover (WeightedBound largeBound) (child 7) := by
  have he : child 7 = BB6.Agent3Raw139E1ZeroRDD0OneRB.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 435 ≤ finiteBound by decide) finite_le_large) BB6.Agent3Raw139E1ZeroRDD0OneRB.weighted

theorem accepted13 : Cover (WeightedBound largeBound) (child 13) := by
  have he : child 13 = BB6.Agent3Raw139E1ZeroRDD0ZeroRD.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 679 ≤ finiteBound by decide) finite_le_large) BB6.Agent3Raw139E1ZeroRDD0ZeroRD.weighted

theorem accepted16 : Cover (WeightedBound largeBound) (child 16) := by
  have he : child 16 = BB6.Agent3Raw139E1ZeroRDD0ZeroLE.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 456 ≤ finiteBound by decide) finite_le_large) BB6.Agent3Raw139E1ZeroRDD0ZeroLE.weighted

theorem accepted17 : Cover (WeightedBound largeBound) (child 17) := by
  have he : child 17 = BB6.Agent3Raw139E1ZeroRDD0ZeroRE.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 533 ≤ finiteBound by decide) finite_le_large) BB6.Agent3Raw139E1ZeroRDD0ZeroRE.weighted

theorem accepted21 : Cover (WeightedBound largeBound) (child 21) := by
  have he : child 21 = BB6.Agent3Raw139E1ZeroRDD0ZeroRF.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 394 ≤ finiteBound by decide) finite_le_large) BB6.Agent3Raw139E1ZeroRDD0ZeroRF.weighted

theorem accepted22 : Cover (WeightedBound largeBound) (child 22) := by
  have he : child 22 = BB6.Agent3D0LF1Spine.pRoot := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact BB6.Agent3D0LF1Aggregate.parent_cover

theorem accepted23 : Cover (WeightedBound largeBound) (child 23) := by
  have he : child 23 = BB6.Agent14Raw139D0OneRF.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 6250 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent14Raw139D0OneRF.all_completions_weighted

/-- Exact E1=0RD parent reduction: eleven ordinary transition codes remain. -/
theorem cover_of_residual (h : ∀ i ∈ residual, Cover (WeightedBound largeBound) (child i)) :
    Cover (WeightedBound largeBound) BB6.Agent3Raw139E1ZeroRDD0Split.parent := by
  apply parent_cover largeBound (Nat.le_trans (show 11 ≤ finiteBound by decide) finite_le_large)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by
    have hlt := i.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  all_goals subst i
  · exact accepted0
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact accepted7
  · exact cycle8 largeBound
  · exact h 9 (by decide)
  · exact cycle10 largeBound
  · exact h 11 (by decide)
  · exact cycle12 largeBound
  · exact accepted13
  · exact cycle14 largeBound
  · exact cycle15 largeBound
  · exact accepted16
  · exact accepted17
  · exact h 18 (by decide)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact accepted21
  · exact accepted22
  · exact accepted23

theorem champion_cover_of_residual
    (h : ∀ i ∈ residual, Cover (WeightedBound largeBound) (child i)) :
    Cover (WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7)) BB6.Agent3Raw139E1ZeroRDD0Split.parent :=
  lift_hybrid_cover BB6.Agent3Raw139E1ZeroRDD0Split.parent (cover_of_residual h)

#print axioms residual_count
#print axioms accepted23
#print axioms residual_nodup
#print axioms champion_cover_of_residual
end BB6.Agent3Raw139E1ZeroRDD0Half
