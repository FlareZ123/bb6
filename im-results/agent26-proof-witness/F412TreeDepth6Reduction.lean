import F412Depth6TwoReduction
import F412TreePointwise
import F412TreeA10LC
import F412TreeA10LE
import F412TreeA10LF
import F412TreeA10RD
import F412TreeA10RE
import F412TreeA11LA
import F412TreeA11LC
import F412TreeA11LD
import F412TreeA11LE
import F412TreeA11LF
import F412TreeA11RA
import F412TreeA11RD
import F412TreeA11RE
import F412TreeA11RF

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412TreeReduction
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412Depth6Two

def fTreeClosed : List (Fin 9 × Move) := [
  (⟨6, by decide⟩, ⟨false,false,2⟩),
  (⟨6, by decide⟩, ⟨false,false,4⟩),
  (⟨6, by decide⟩, ⟨false,false,5⟩),
  (⟨6, by decide⟩, ⟨false,true,3⟩),
  (⟨6, by decide⟩, ⟨false,true,4⟩),
  (⟨6, by decide⟩, ⟨true,false,0⟩),
  (⟨6, by decide⟩, ⟨true,false,2⟩),
  (⟨6, by decide⟩, ⟨true,false,3⟩),
  (⟨6, by decide⟩, ⟨true,false,4⟩),
  (⟨6, by decide⟩, ⟨true,false,5⟩),
  (⟨6, by decide⟩, ⟨true,true,0⟩),
  (⟨6, by decide⟩, ⟨true,true,3⟩),
  (⟨6, by decide⟩, ⟨true,true,4⟩),
  (⟨6, by decide⟩, ⟨true,true,5⟩)
]

theorem fTreeClosed_length : fTreeClosed.length = 14 := by decide
theorem fTreeClosed_in_remaining125 : ∀ e ∈ fTreeClosed, e ∈ fRemaining125 := by decide

theorem fTreeClosed_sound (B : Nat) (hB : 10008 ≤ B)
    (e : Fin 9 × Move) (he : e ∈ fTreeClosed)
    (m : Machine) (hm : compatible (fChild e.1 e.2) m) : WeightedBound B m := by
  have hs : e = (⟨6, by decide⟩, ⟨false,false,2⟩) ∨
      e = (⟨6, by decide⟩, ⟨false,false,4⟩) ∨
      e = (⟨6, by decide⟩, ⟨false,false,5⟩) ∨
      e = (⟨6, by decide⟩, ⟨false,true,3⟩) ∨
      e = (⟨6, by decide⟩, ⟨false,true,4⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,false,0⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,false,2⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,false,3⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,false,4⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,false,5⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,true,0⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,true,3⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,true,4⟩) ∨
      e = (⟨6, by decide⟩, ⟨true,true,5⟩) := by
    simpa [fTreeClosed] using he
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst e
    exact BB6.Agent26F412TreeA10LC.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA10LE.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA10LF.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA10RD.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA10RE.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11LA.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11LC.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11LD.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11LE.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11LF.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11RA.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11RD.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11RE.parent_sound B hB m hm
  · subst e
    exact BB6.Agent26F412TreeA11RF.parent_sound B hB m hm

/-- Depth-six residual is now exactly one explicit eleven-row cylinder.
All other retained siblings have strictly earlier branching depth. -/
def fRemaining110 : List (Fin 9 × Move) :=
  fRemaining125.filter (fun e => !(decide (e ∈ fTreeClosed ∨ e = (⟨6, by decide⟩, ⟨false,false,3⟩))))

theorem fRemaining110_length : fRemaining110.length = 110 := by decide
theorem fRemaining110_early : ∀ e ∈ fRemaining110, e.1.val < 6 := by decide

def fOpenLeaf : PartialMachine := BB6.Agent26F412TreeA10LD.e0

def FDisposition110Leaf (B : Nat) (m : Machine) : Prop :=
  WeightedBound B m ∨
  compatible fOpenLeaf m ∨
  ∃ e ∈ fRemaining110, compatible (fChild e.1 e.2) m

theorem fResidualSound110Leaf (B : Nat) (hB : fMoves+1 ≤ B)
    (hclock : HaltsAfter fLiteral fMoves) :
    ∀ m, compatible fResidual m → FDisposition110Leaf B m := by
  have hsmall : 10008 ≤ B := by unfold fMoves at hB; omega
  intro m hm
  rcases fResidualSound125 B hB hclock m hm with hb | ⟨e,he,hc⟩
  · exact Or.inl hb
  · by_cases ht : e ∈ fTreeClosed
    · exact Or.inl (fTreeClosed_sound B hsmall e ht m hc)
    · by_cases ho : e = (⟨6, by decide⟩, ⟨false,false,3⟩)
      · subst e
        rcases BB6.Agent26F412TreeA10LD.parent_disposition B hsmall m hc with hb | hl
        · exact Or.inl hb
        · exact Or.inr (Or.inl hl)
      · refine Or.inr (Or.inr ⟨e, ?_, hc⟩)
        simp [fRemaining110,he,ht]
        exact ho

#print axioms fTreeClosed_sound
#print axioms fRemaining110_length
#print axioms fRemaining110_early
#print axioms fResidualSound110Leaf
end BB6.Agent26F412TreeReduction
