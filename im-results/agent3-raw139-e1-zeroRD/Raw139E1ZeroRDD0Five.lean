import Raw139E1ZeroRDD0Half
import A3E1ZeroRDD0ZeroRACover
import A3E1ZeroRDD0ZeroRBCover
import A3E1ZeroRDD0OneLBCover
import A3E1ZeroRDD0ZeroRCCover
import A3E1ZeroRDD0OneRCCover
import A3E1ZeroRDD0OneLECover

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1ZeroRDD0Five
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent3Raw139E1ZeroRDD0Split BB6.Agent3Raw139D0OneLFTarget

def residual : List (Fin 24) := [2, 3, 4, 19, 20]
theorem residual_count : residual.length = 5 := by decide
theorem residual_nodup : residual.Nodup := by decide

theorem accepted1 : Cover (WeightedBound largeBound) (child 1) := by
  have he : child 1 = BB6.Agent3Raw139E1ZeroRDD0ZeroRA.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 282 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0ZeroRA.weighted

theorem accepted5 : Cover (WeightedBound largeBound) (child 5) := by
  have he : child 5 = BB6.Agent3Raw139E1ZeroRDD0ZeroRB.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 1064 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0ZeroRB.weighted

theorem accepted6 : Cover (WeightedBound largeBound) (child 6) := by
  have he : child 6 = BB6.Agent3Raw139E1ZeroRDD0OneLB.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 580 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0OneLB.weighted

theorem accepted9 : Cover (WeightedBound largeBound) (child 9) := by
  have he : child 9 = BB6.Agent3Raw139E1ZeroRDD0ZeroRC.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 350 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0ZeroRC.weighted

theorem accepted11 : Cover (WeightedBound largeBound) (child 11) := by
  have he : child 11 = BB6.Agent3Raw139E1ZeroRDD0OneRC.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 272 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0OneRC.weighted

theorem accepted18 : Cover (WeightedBound largeBound) (child 18) := by
  have he : child 18 = BB6.Agent3Raw139E1ZeroRDD0OneLE.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 4581 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0OneLE.weighted

/-- Consume the six exact accepted children of the previous eleven-way interface. -/
theorem cover_of_residual (h : ∀ i ∈ residual, Cover (WeightedBound largeBound) (child i)) :
    Cover (WeightedBound largeBound) BB6.Agent3Raw139E1ZeroRDD0Split.parent := by
  apply BB6.Agent3Raw139E1ZeroRDD0Half.cover_of_residual
  intro i hi
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 11 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by
    simpa [BB6.Agent3Raw139E1ZeroRDD0Half.residual] using hi
  rcases hcases with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  all_goals subst i
  · exact accepted1
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact accepted5
  · exact accepted6
  · exact accepted9
  · exact accepted11
  · exact accepted18
  · exact h 19 (by decide)
  · exact h 20 (by decide)

theorem champion_cover_of_residual
    (h : ∀ i ∈ residual, Cover (WeightedBound largeBound) (child i)) :
    Cover (WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7)) BB6.Agent3Raw139E1ZeroRDD0Split.parent :=
  lift_hybrid_cover BB6.Agent3Raw139E1ZeroRDD0Split.parent (cover_of_residual h)

#print axioms residual_count
#print axioms residual_nodup
#print axioms champion_cover_of_residual
end BB6.Agent3Raw139E1ZeroRDD0Five
