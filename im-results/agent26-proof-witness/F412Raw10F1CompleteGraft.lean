import F412F1CompleteReduction
import F412Raw10RefinedGraft

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412Raw10F1CompleteGraft
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49Box
open BB6.Agent26F412Graft BB6.Agent26F412Raw10RefinedGraft
open BB6.Agent26F412F1CompleteReduction

def remaining : List RBox := graftBoxes openBoxesWithF412112 newTables

theorem remaining_exact (m : Machine) :
    (∃ r ∈ remaining, Fits r m) ↔
      (∃ r ∈ openBoxesWithF412112, Fits r m) ∧
      ∀ p ∈ newTables, ¬ compatible p m :=
  graftBoxes_exact _ _ m

def parentCover (B : Nat) (hB : 24908 ≤ B)
    (hOpen : ∀ r ∈ remaining, ∀ m, Fits r m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC :=
  parentCoverWithF412112 B (by omega)
    (graftBoxes_consume B _ _ (newTables_sound B hB) hOpen)

#eval remaining.length
#eval (remaining.map boxVolume).sum
#print axioms remaining_exact
#print axioms parentCover
end BB6.Agent26F412Raw10F1CompleteGraft
