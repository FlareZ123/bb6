import Raw49Canonical34AfterRaw43KernelBridge
import Raw46Canonical37Conditional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Raw46 successor after the actual Raw42/43/49 Canonical34 chain.
The retained occurrence is checked again on the later exact roster. -/
namespace BB6.Agent12Raw46AfterCanonical34Conditional
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch BB6ChampionArithmetic

abbrev p46 := BB6.Agent12Raw46Canonical37Conditional.p46
noncomputable abbrev baseRoster :=
  BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge.roster34
abbrev removedParents : List PartialMachine := [p46]

theorem parent_count34 :
    (baseRoster.filter (fun e => sameTable e.2 p46)).length = 1 := by decide
theorem parent_id34 :
    (baseRoster.filter (fun e => sameTable e.2 p46)).map Prod.fst = [BB6.Agent12Raw46Canonical37Conditional.raw46Path] := by decide
theorem parent_root :
    p46 initialSlot = some (some ⟨true,true,1⟩) :=
  BB6.Agent12Raw46Canonical37Conditional.p46_root

theorem parents_root :
    ∀ p ∈ removedParents, p initialSlot = some (some ⟨true,true,1⟩) := by
  intro p hp
  have he : p = p46 := by simpa [removedParents] using hp
  subst p
  exact parent_root

theorem parents_cover (hp : Cover (WeightedBound 6766859) p46) :
    ∀ p ∈ removedParents, Cover (WeightedBound 6766859) p := by
  intro p hm
  have he : p = p46 := by simpa [removedParents] using hm
  subst p
  exact hp

noncomputable def roster33 := removeParents removedParents baseRoster
theorem count33 : roster33.length = 33 := by decide
theorem removed_parent_absent :
    (roster33.filter (fun e => sameTable e.2 p46)).length = 0 := by decide

theorem conditional_sound (hp : Cover (WeightedBound 6766859) p46) :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster33, TNFQuotientCompatible e.2 m := by
  apply removeParents_sound (parents := removedParents)
    (roster := baseRoster)
    BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge.sound_integrated
    parents_root (parents_cover hp)

theorem conditional_exact_at_champion
    (hp : Cover (WeightedBound 6766859) p46)
    (hLeaves : ∀ e ∈ roster33,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    (conditional_sound hp) hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms parent_count34
#print axioms parent_id34
#print axioms parent_root
#print axioms count33
#print axioms removed_parent_absent
#print axioms conditional_sound
#print axioms conditional_exact_at_champion
end BB6.Agent12Raw46AfterCanonical34Conditional
