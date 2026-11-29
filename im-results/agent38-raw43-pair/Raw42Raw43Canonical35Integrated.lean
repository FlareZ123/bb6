import Raw42Raw43Canonical35Conditional
import Raw42Canonical36AfterRaw47
import Raw43ParentComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Unconditional parent-Cover consumption for the combined Raw42 + Raw43 removal
from the authenticated Raw47-after-Raw112 Canonical37 lineage.  The conditional
geometry is reused verbatim; the two local parent Covers are independently
source-accepted and discharged here.
-/

namespace BB6.Agent38Raw42Raw43Canonical35Integrated

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

abbrev p42 : PartialMachine :=
  BB6.Agent10Raw42Raw43Canonical35Conditional.p42
abbrev p43 : PartialMachine :=
  BB6.Agent10Raw42Raw43Canonical35Conditional.p43
noncomputable abbrev roster35 :=
  BB6.Agent10Raw42Raw43Canonical35Conditional.roster35

theorem raw42_cover :
    Cover (WeightedBound 6766859) p42 :=
  BB6.Agent10Raw42Canonical36AfterRaw47.p42_cover

theorem raw43_literal_agreement :
    p43 = BB6.Agent25Raw43Parent.parent :=
  sameTable_sound (by decide)

theorem raw43_cover :
    Cover (WeightedBound 6766859) p43 := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hcompat : compatible BB6.Agent25Raw43Parent.parent m := by
    rw [← raw43_literal_agreement]
    exact hm
  have hparent :=
    BB6.Agent38Raw43ParentComplete.cover.sound m hcompat k d hk hd
  exact Nat.le_trans hparent (by decide : 11292 ≤ 6766859)

theorem sound_integrated :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster35, TNFQuotientCompatible e.2 m :=
  BB6.Agent10Raw42Raw43Canonical35Conditional.conditional_sound
    raw42_cover raw43_cover

theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ roster35,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  BB6.Agent10Raw42Raw43Canonical35Conditional.conditional_exact_at_champion
    raw42_cover raw43_cover hLeaves

#print axioms raw42_cover
#print axioms raw43_literal_agreement
#print axioms raw43_cover
#print axioms sound_integrated
#print axioms exact_at_champion_score

end BB6.Agent38Raw42Raw43Canonical35Integrated
