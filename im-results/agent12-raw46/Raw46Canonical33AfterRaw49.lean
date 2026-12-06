import Raw46AfterCanonical34Conditional
import Raw46KernelBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent12Raw46Canonical33AfterRaw49
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster BB6ChampionArithmetic

abbrev p46 : PartialMachine := BB6.Agent12Raw46AfterCanonical34Conditional.p46
noncomputable abbrev roster33 := BB6.Agent12Raw46AfterCanonical34Conditional.roster33

theorem literal_eq_parent :
    p46 = BB6.Agent12Raw46KernelBridge.parent :=
  sameTable_sound (by decide)

theorem p46_cover : Cover (WeightedBound 6766859) p46 := by
  rw [literal_eq_parent]
  exact BB6.Agent12Raw46KernelBridge.cover

theorem count33 : roster33.length = 33 :=
  BB6.Agent12Raw46AfterCanonical34Conditional.count33

theorem sound_integrated :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster33, TNFQuotientCompatible e.2 m :=
  BB6.Agent12Raw46AfterCanonical34Conditional.conditional_sound p46_cover

theorem sound_at (B : Nat) (hFloor : 6766859 ≤ B) :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound B m ∨
        ∃ e ∈ roster33, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound_integrated m hm with hs | hr
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hs k d hk hd) hFloor)
  · exact Or.inr hr

theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ roster33,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  BB6.Agent12Raw46AfterCanonical34Conditional.conditional_exact_at_champion p46_cover hLeaves

#print axioms literal_eq_parent
#print axioms p46_cover
#print axioms count33
#print axioms sound_integrated
#print axioms sound_at
#print axioms exact_at_champion_score
end BB6.Agent12Raw46Canonical33AfterRaw49
