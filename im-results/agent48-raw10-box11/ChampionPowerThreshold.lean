import ChampionScoreLargeThreshold

namespace BB6.Agent48ChampionPowerThreshold
open BB6ChampionArithmetic
open BB6Coverage.Agent48DirectRoot
open BB6.Agent38ChampionThreshold
open BB6.Agent10LargeThreshold

/-- All counter upper bounds of the form 2^e with e no larger than the
    second increment's right parameter are below the exact champion score.
    No evaluation of the power or of the champion score is required. -/
theorem champion_ge_pow (e : Nat) (he : e ≤ nextRight 63) :
    2^e ≤ proposedTM63Moves + 7 := by
  calc
    2^e ≤ 2^(nextRight 63) := Nat.pow_le_pow_right (by decide) he
    _ ≤ proposedIncrementCost ((nextMarker 2)%3) 6
      (nextExponent 2 6 63) (nextRight 63) := increment_ge_pow _ _ _ _
    _ ≤ (sectionResult 7 2 6 63).cost := second_increment_le_section 5 2 6 63
    _ ≤ proposedTM63Moves + 7 := first_section_cost_le_champion_score

theorem champion_ge_pow677300 : 2^677300 ≤ proposedTM63Moves + 7 :=
  champion_ge_pow 677300 (by decide +kernel)

#print axioms champion_ge_pow
#print axioms champion_ge_pow677300
end BB6.Agent48ChampionPowerThreshold
