import F412F1Complete
import F412TreeDepth5Reduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1CompleteReduction
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412TreeReduction BB6.Agent26F412F1Reduction

def newSiblings : List (Fin 9 × Move) :=
  BB6.Agent26F412F1Complete.moves.map fun mv => (5,mv)

theorem newSiblings_length : newSiblings.length = 12 := by decide
theorem newSiblings_in_remaining104 : ∀ e ∈ newSiblings, e ∈ fRemaining104 := by decide

def fRemaining92 : List (Fin 9 × Move) :=
  fRemaining104.filter fun e => !(decide (e ∈ newSiblings))

theorem fRemaining92_length : fRemaining92.length = 92 := by decide
theorem fRemaining92_early : ∀ e ∈ fRemaining92, e.1.val < 5 := by decide

theorem newSiblings_sound (B : Nat) (hB : 24908 ≤ B)
    (e : Fin 9 × Move) (he : e ∈ newSiblings)
    (m : Machine) (hm : compatible (fChild e.1 e.2) m) : WeightedBound B m := by
  obtain ⟨mv,hv,rfl⟩ := List.mem_map.mp he
  exact BB6.Agent26F412F1Complete.sibling_cover B hB mv hv m hm

def newTables : List PartialMachine :=
  newSiblings.map fun e => fChild e.1 e.2

theorem newTables_sound (B : Nat) (hB : 24908 ≤ B)
    (p : PartialMachine) (hp : p ∈ newTables)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact newSiblings_sound B hB e he m hm

def FDisposition92Leaf (B : Nat) (m : Machine) : Prop :=
  WeightedBound B m ∨ compatible fOpenLeaf m ∨
  ∃ e ∈ fRemaining92, compatible (fChild e.1 e.2) m

theorem fResidualSound92Leaf (B : Nat) (hB : fMoves+1 ≤ B)
    (hclock : HaltsAfter fLiteral fMoves) :
    ∀ m, compatible fResidual m → FDisposition92Leaf B m := by
  have hsmall : 24908 ≤ B := by unfold fMoves at hB; omega
  intro m hm
  rcases fResidualSound104Leaf B hB hclock m hm with hb | hl | ⟨e,he,hc⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inl hl)
  · by_cases ht : e ∈ newSiblings
    · exact Or.inl (newSiblings_sound B hsmall e ht m hc)
    · refine Or.inr (Or.inr ⟨e, ?_, hc⟩)
      simp [fRemaining92,he,ht]

#print axioms newTables_sound
#print axioms fRemaining92_length
#print axioms fRemaining92_early
#print axioms fResidualSound92Leaf
end BB6.Agent26F412F1CompleteReduction
