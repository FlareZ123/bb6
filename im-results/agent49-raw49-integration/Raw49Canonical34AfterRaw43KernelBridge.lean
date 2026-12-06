import Raw49AfterCanonical35Conditional
import Raw49KernelBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Final prepared Raw49 edge after the authenticated Raw42 -> Raw43 Canonical35
successor. The accepted Raw49 parent Cover is transported into the exact
Canonical35 kernel environment by Raw49KernelBridge; no legacy aggregate
object is imported directly here.
-/

namespace BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge

open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent31FourHoleRoster BB6.Agent50TNFPilot BB6ChampionArithmetic

abbrev p49 : PartialMachine :=
  BB6.Agent24Raw49AfterCanonical35Conditional.p49

noncomputable abbrev roster34 :=
  BB6.Agent24Raw49AfterCanonical35Conditional.roster34

/-- The exact path-addressed Raw49 parent is the kernel-transported parent. -/
theorem literal_eq_parent :
    p49 = BB6.Agent49Raw49KernelBridge.parent :=
  sameTable_sound (by decide)

/-- Lift the accepted local 7,014 Cover to the common Canonical35 floor. -/
theorem p49_cover :
    Cover (WeightedBound 6766859) p49 := by
  rw [literal_eq_parent]
  exact BB6.Agent49Raw49KernelBridge.cover

/-- The exact 35 -> 34 roster size is preserved by the final bridge. -/
theorem count34 : roster34.length = 34 :=
  BB6.Agent24Raw49AfterCanonical35Conditional.count34

theorem sound_integrated :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster34, TNFQuotientCompatible e.2 m :=
  BB6.Agent24Raw49AfterCanonical35Conditional.conditional_sound p49_cover

theorem sound_at (B : Nat) (hFloor : 6766859 ≤ B) :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound B m ∨
        ∃ e ∈ roster34, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound_integrated m hm with hsmall | hrest
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hsmall k d hk hd) hFloor)
  · exact Or.inr hrest

theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ roster34,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  BB6.Agent24Raw49AfterCanonical35Conditional.conditional_exact_at_champion
    p49_cover hLeaves

#print axioms literal_eq_parent
#print axioms p49_cover
#print axioms count34
#print axioms sound_integrated
#print axioms sound_at
#print axioms exact_at_champion_score

end BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge
