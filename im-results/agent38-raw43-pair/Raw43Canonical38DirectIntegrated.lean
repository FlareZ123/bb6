import Raw43Canonical38DirectConditional
import Raw43ParentComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Discharge the direct Canonical38 -> 37 Raw43 conditional cut with the
source-accepted complete Raw43 parent Cover.  The parent theorem is imported
from its authenticated 23-input proof artifact; the conditional predecessor
is separately authenticated by the existing direct Canonical38 consumer.
-/

namespace BB6.Agent38Raw43Canonical38DirectIntegrated

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

abbrev p43 : PartialMachine :=
  BB6.Agent25Raw43Canonical38DirectConditional.p43
noncomputable abbrev roster37 :=
  BB6.Agent25Raw43Canonical38DirectConditional.roster37

theorem raw43_literal_agreement :
    p43 = BB6.Agent25Raw43Parent.parent :=
  sameTable_sound (by decide)

theorem raw43_cover :
    Cover (WeightedBound (proposedTM63Moves + 7)) p43 := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hcompat : compatible BB6.Agent25Raw43Parent.parent m := by
    rw [← raw43_literal_agreement]
    exact hm
  have hparent :=
    BB6.Agent38Raw43ParentComplete.cover.sound m hcompat k d hk hd
  exact Nat.le_trans hparent
    (Nat.le_trans (by decide : 11292 ≤ 6766859)
      BB6.Agent38ChampionThreshold.champion_score_ge_6766859)

theorem sound_integrated :
    ∀ m, compatible root m →
      WeightedBound (proposedTM63Moves + 7) m ∨
        ∃ e ∈ roster37, TNFQuotientCompatible e.2 m :=
  BB6.Agent25Raw43Canonical38DirectConditional.conditional_sound raw43_cover

theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ roster37,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  BB6.Agent25Raw43Canonical38DirectConditional.conditional_exact_at_champion
    raw43_cover hLeaves

#print axioms raw43_literal_agreement
#print axioms raw43_cover
#print axioms sound_integrated
#print axioms exact_at_champion_score

end BB6.Agent38Raw43Canonical38DirectIntegrated
