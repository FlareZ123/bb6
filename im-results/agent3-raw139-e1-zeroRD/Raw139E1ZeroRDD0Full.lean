import Raw139E1ZeroRDD0Five
import A3E1ZeroRDD0OneLACover
import A3E1ZeroRDD0OneRACover
import A3E1ZeroRDD0ZeroLBCover
import A3E1ZeroRDD0OneRECover
import A3E1ZeroRDD0ZeroLFCover

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1ZeroRDD0Full
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent3Raw139E1ZeroRDD0Split BB6.Agent3Raw139D0OneLFTarget

theorem accepted2 : Cover (WeightedBound largeBound) (child 2) := by
  have he : child 2 = BB6.Agent3Raw139E1ZeroRDD0OneLA.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 13621 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0OneLA.weighted

theorem accepted3 : Cover (WeightedBound largeBound) (child 3) := by
  have he : child 3 = BB6.Agent3Raw139E1ZeroRDD0OneRA.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 3971 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0OneRA.weighted

theorem accepted4 : Cover (WeightedBound largeBound) (child 4) := by
  have he : child 4 = BB6.Agent3Raw139E1ZeroRDD0ZeroLB.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 16788 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0ZeroLB.weighted

theorem accepted19 : Cover (WeightedBound largeBound) (child 19) := by
  have he : child 19 = BB6.Agent3Raw139E1ZeroRDD0OneRE.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 2188 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0OneRE.weighted

theorem accepted20 : Cover (WeightedBound largeBound) (child 20) := by
  have he : child 20 = BB6.Agent3Raw139E1ZeroRDD0ZeroLF.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  exact lift_cover (Nat.le_trans (show 4011 ≤ finiteBound by decide) finite_le_large)
    BB6.Agent3Raw139E1ZeroRDD0ZeroLF.weighted

/-- All 24 ordinary D0 choices and its halt sibling, provided by the actual
    source-checked children and previously accepted split interfaces. -/
theorem parent_cover : Cover (WeightedBound largeBound) BB6.Agent3Raw139E1ZeroRDD0Split.parent := by
  apply BB6.Agent3Raw139E1ZeroRDD0Five.cover_of_residual
  intro i hi
  have hcases : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 19 ∨ i = 20 := by
    simpa [BB6.Agent3Raw139E1ZeroRDD0Five.residual] using hi
  rcases hcases with hi|hi|hi|hi|hi
  all_goals subst i
  · exact accepted2
  · exact accepted3
  · exact accepted4
  · exact accepted19
  · exact accepted20

theorem champion_cover :
    Cover (WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7)) BB6.Agent3Raw139E1ZeroRDD0Split.parent :=
  lift_hybrid_cover BB6.Agent3Raw139E1ZeroRDD0Split.parent parent_cover

#print axioms parent_cover
#print axioms champion_cover
end BB6.Agent3Raw139E1ZeroRDD0Full
