import F412TreeDepth6Reduction
import F412TreeF10LB
import F412TreeF10LF
import F412TreeF11LA
import F412TreeF11LB
import F412TreeF11LF
import F412TreeF11RB

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1Reduction
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412TreeReduction

def fF1Closed : List (Fin 9 × Move) := [
  (⟨5, by decide⟩, ⟨false,false,1⟩),
  (⟨5, by decide⟩, ⟨false,false,5⟩),
  (⟨5, by decide⟩, ⟨true,false,0⟩),
  (⟨5, by decide⟩, ⟨true,false,1⟩),
  (⟨5, by decide⟩, ⟨true,false,5⟩),
  (⟨5, by decide⟩, ⟨true,true,1⟩)
]

theorem fF1Closed_length : fF1Closed.length = 6 := by decide
theorem fF1Closed_in_remaining110 : ∀ e ∈ fF1Closed, e ∈ fRemaining110 := by decide

theorem fF1Closed_sound (B : Nat) (hB : 10008 ≤ B)
    (e : Fin 9 × Move) (he : e ∈ fF1Closed)
    (m : Machine) (hm : compatible (fChild e.1 e.2) m) : WeightedBound B m := by
  have hs : e = (⟨5, by decide⟩, ⟨false,false,1⟩) ∨
      e = (⟨5, by decide⟩, ⟨false,false,5⟩) ∨
      e = (⟨5, by decide⟩, ⟨true,false,0⟩) ∨
      e = (⟨5, by decide⟩, ⟨true,false,1⟩) ∨
      e = (⟨5, by decide⟩, ⟨true,false,5⟩) ∨
      e = (⟨5, by decide⟩, ⟨true,true,1⟩) := by
    simpa [fF1Closed] using he
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5
  · subst e
    exact BB6.Agent26F412TreeF10LB.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeF10LF.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeF11LA.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeF11LB.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeF11LF.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeF11RB.parent_sound B hB m hm

def fRemaining104 : List (Fin 9 × Move) :=
  fRemaining110.filter (fun e => !(decide (e ∈ fF1Closed)))
theorem fRemaining104_length : fRemaining104.length = 104 := by decide
theorem fRemaining104_early : ∀ e ∈ fRemaining104, e.1.val < 6 := by decide

def FDisposition104Leaf (B : Nat) (m : Machine) : Prop :=
  WeightedBound B m ∨ compatible fOpenLeaf m ∨
  ∃ e ∈ fRemaining104, compatible (fChild e.1 e.2) m

theorem fResidualSound104Leaf (B : Nat) (hB : fMoves+1 ≤ B)
    (hclock : HaltsAfter fLiteral fMoves) :
    ∀ m, compatible fResidual m → FDisposition104Leaf B m := by
  have hsmall : 10008 ≤ B := by unfold fMoves at hB; omega
  intro m hm
  rcases fResidualSound110Leaf B hB hclock m hm with hb | hl | ⟨e,he,hc⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inl hl)
  · by_cases ht : e ∈ fF1Closed
    · exact Or.inl (fF1Closed_sound B hsmall e ht m hc)
    · refine Or.inr (Or.inr ⟨e, ?_, hc⟩)
      simp [fRemaining104,he,ht]

#print axioms fF1Closed_sound
#print axioms fRemaining104_length
#print axioms fRemaining104_early
#print axioms fResidualSound104Leaf
end BB6.Agent26F412F1Reduction
