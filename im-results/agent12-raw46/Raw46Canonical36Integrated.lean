import Raw46Canonical37Conditional
import Raw46PackedRootComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Prepared only: requires the authenticated Canonical37 predecessor and the
unconditional Raw46 packed root. Never count the decrement before this
source's exact membership, literal-equality, Cover and axiom checks pass.
-/
namespace BB6.Agent12Raw46Canonical36Integrated

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent47CanonicalFrontier BB6.Agent31FourHoleRoster BB6ChampionArithmetic

abbrev p46 := BB6.Agent12Raw46Canonical37Conditional.p46
noncomputable abbrev roster36 := BB6.Agent12Raw46Canonical37Conditional.roster36

theorem literal_eq_parent :
    p46 = BB6.Agent12Raw46.parent := sameTable_sound (by decide)

theorem p46_cover : Cover (WeightedBound 6766859) p46 := by
  rw [literal_eq_parent]
  refine Cover.leaf _ ?_
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent12Raw46.cover.sound m hm k d hk hd) (by decide)

theorem count36 : roster36.length = 36 :=
  BB6.Agent12Raw46Canonical37Conditional.count36

theorem sound_integrated :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster36, TNFQuotientCompatible e.2 m :=
  BB6.Agent12Raw46Canonical37Conditional.conditional_sound p46_cover

theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ roster36,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  BB6.Agent12Raw46Canonical37Conditional.conditional_exact_at_champion p46_cover hLeaves

#print axioms literal_eq_parent
#print axioms p46_cover
#print axioms count36
#print axioms sound_integrated
#print axioms exact_at_champion_score

end BB6.Agent12Raw46Canonical36Integrated
