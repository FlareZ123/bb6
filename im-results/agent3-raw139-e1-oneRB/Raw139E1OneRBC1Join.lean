import Raw139E1OneRBC1Split
import A3E1OneRBC1Code04Cover
import A3E1OneRBC1Code05Cover
import A3E1OneRBC1Code06Cover
import A3E1OneRBC1Code08Cover
import A3E1OneRBC1Code09Cover

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1OneRBC1Join
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent3PackedAudit BB6.Agent3PackedCycle
open BB6.Agent3Raw139E1OneRBC1Split

def bound : Nat := 1048576
def remaining : List (Fin 24) := [0,2,10,13,15,17,18,19,20,21,22,23]
theorem remaining_count : remaining.length = 12 := by decide
theorem remaining_nodup : remaining.Nodup := by decide

theorem accepted4 : Cover (WeightedBound bound) (child 4) := by
  have he : child 4 = BB6.Agent3Raw139E1OneRBC1Code04.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  refine lift_cover ?_ BB6.Agent3Raw139E1OneRBC1Code04.weighted
  decide +kernel

theorem accepted5 : Cover (WeightedBound bound) (child 5) := by
  have he : child 5 = BB6.Agent3Raw139E1OneRBC1Code05.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  refine lift_cover ?_ BB6.Agent3Raw139E1OneRBC1Code05.weighted
  decide +kernel

theorem accepted6 : Cover (WeightedBound bound) (child 6) := by
  have he : child 6 = BB6.Agent3Raw139E1OneRBC1Code06.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  refine lift_cover ?_ BB6.Agent3Raw139E1OneRBC1Code06.weighted
  decide +kernel

theorem accepted8 : Cover (WeightedBound bound) (child 8) := by
  have he : child 8 = BB6.Agent3Raw139E1OneRBC1Code08.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  refine lift_cover ?_ BB6.Agent3Raw139E1OneRBC1Code08.weighted
  decide +kernel

theorem accepted9 : Cover (WeightedBound bound) (child 9) := by
  have he : child 9 = BB6.Agent3Raw139E1OneRBC1Code09.parent := tableOK_sound _ _ (by decide +kernel)
  rw [he]
  refine lift_cover ?_ BB6.Agent3Raw139E1OneRBC1Code09.weighted
  decide +kernel

theorem cover_of_remaining
    (h : ∀ i ∈ remaining, Cover (WeightedBound bound) (child i)) :
    Cover (WeightedBound bound) BB6.Agent3Raw139E1OneRBC1Split.parent := by
  apply cover_of_residual bound (by decide)
  intro i hi
  have hc : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 8 ∨ i = 9 ∨ i ∈ remaining := by
    have ht : ∀ j : Fin 24, j ∈ residual → j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j ∈ remaining := by decide +kernel
    exact ht i hi
  rcases hc with hc|hc|hc|hc|hc|hc
  · subst i; exact accepted4
  · subst i; exact accepted5
  · subst i; exact accepted6
  · subst i; exact accepted8
  · subst i; exact accepted9
  · exact h i hc

#print axioms remaining_count
#print axioms remaining_nodup
#print axioms cover_of_remaining
end BB6.Agent3Raw139E1OneRBC1Join
