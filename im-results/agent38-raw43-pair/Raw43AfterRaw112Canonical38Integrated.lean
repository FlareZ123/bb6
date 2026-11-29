import Raw43AfterRaw112Canonical38Conditional
import Raw43ParentComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Unconditional Raw43 parent-Cover consumption on the source-accepted
Raw112-after-Raw39 Canonical38 frontier.  The complete parent theorem is
imported from the separately source-audited 23-input artifact.
-/

namespace BB6.Agent38Raw43AfterRaw112Canonical38Integrated

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

abbrev p43 : PartialMachine :=
  BB6.Agent38Raw43AfterRaw112Canonical38Conditional.p43
noncomputable abbrev roster37 :=
  BB6.Agent38Raw43AfterRaw112Canonical38Conditional.roster37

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
  BB6.Agent38Raw43AfterRaw112Canonical38Conditional.conditional_sound raw43_cover

theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ roster37,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  BB6.Agent38Raw43AfterRaw112Canonical38Conditional.conditional_exact_at_champion
    raw43_cover hLeaves

#print axioms raw43_literal_agreement
#print axioms raw43_cover
#print axioms sound_integrated
#print axioms exact_at_champion_score

end BB6.Agent38Raw43AfterRaw112Canonical38Integrated
