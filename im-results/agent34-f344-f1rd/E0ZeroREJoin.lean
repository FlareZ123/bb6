import Raw133Base
import Raw131Adapter
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34E0ZRE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot BB6.Agent1Raw133

def parent : PartialMachine := FAR.fromCodes [7,9,0,24,14,24,18,24,17,24,24,24]
def child (c : Nat) : PartialMachine := FAR.fromCodes [7,9,0,24,14,24,18,24,17,c,24,24]
def hardMoves : List Nat := [20,5,9,13,21,2,22,3,7,11,15,23]
def HardBounds : Prop :=
  ∀ c, c ∈ hardMoves → ∀ m, compatible (child c) m → WeightedBound 7014 m

def cut (h : HardBounds) : Cut := .split 6 (4,true) (byCutMove [
  .closed (.cycle 1 7 false (1)),
  .closed (.cycle 1 8 false (1)),
  .closed (.cycle 3 4 false (1)),
  .closed (.cycle 4 3 false (0)),
  .closed (.cycle 10 1 true (0)),
  .bounded (child 20) 7014 (h 20 (by decide)),
  .closed (.cycle 5 5 true (-1)),
  .bounded (child 5) 7014 (h 5 (by decide)),
  .bounded (child 9) 7014 (h 9 (by decide)),
  .bounded (child 13) 7014 (h 13 (by decide)),
  .closed (.cycle 8 1 true (2)),
  .bounded (child 21) 7014 (h 21 (by decide)),
  .bounded (child 2) 7014 (h 2 (by decide)),
  .closed (.cycle 1 8 false (1)),
  .closed (.cycle 3 4 false (1)),
  .closed (.cycle 4 3 false (0)),
  .closed (.cycle 5 2 true (-1)),
  .bounded (child 22) 7014 (h 22 (by decide)),
  .bounded (child 3) 7014 (h 3 (by decide)),
  .bounded (child 7) 7014 (h 7 (by decide)),
  .bounded (child 11) 7014 (h 11 (by decide)),
  .bounded (child 15) 7014 (h 15 (by decide)),
  .closed (.cycle 8 1 true (2)),
  .bounded (child 23) 7014 (h 23 (by decide))
])

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,a⟩
  unfold parent FAR.fromCodes
  split
  next n h => split <;> simp

theorem checked (h : HardBounds) : check 7014 parent 6 (cut h) = true := by rfl
theorem no_residuals (h : HardBounds) : residuals parent 6 (cut h) = [] := by rfl

theorem closed_conditional (h : HardBounds) :
    ∀ m, compatible parent m → WeightedBound 7014 m := by
  intro m hm
  apply bound_of_residuals 7014 7014 _ 6 (cut h) (by decide) (by decide) (support6 _) (by decide) parent_nohalt (checked h) _ m (compatible_quotient_of_compatible _ _ hm)
  simp [no_residuals]
#print axioms closed_conditional
end BB6.Agent34E0ZRE
