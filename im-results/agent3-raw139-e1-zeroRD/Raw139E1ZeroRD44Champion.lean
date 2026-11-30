import Raw139E1ZeroRD44
import Raw139E1ZeroRDD0Full

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent3Raw139E1ZeroRD44
open BB6Coverage BB6.Agent13BlankDelay BB6ChampionArithmetic
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified20Finite

abbrev score : Nat := proposedTM63Moves + 7

theorem exact_target_eq :
    target = BB6.Agent3Raw139E1ZeroRDD0Split.parent :=
  sameTable_sound (by decide +kernel)

theorem target_at_champion : Cover (WeightedBound score) target := by
  rw [exact_target_eq]
  exact BB6.Agent3Raw139E1ZeroRDD0Full.champion_cover

theorem floor_le_score : 1191389403583 ≤ score :=
  Nat.le_trans (by decide : 1191389403583 ≤ 2^63)
    (BB6.Agent3ChampionPow1024.champion_score_ge_pow_of_le 63 (by decide))

/-- Consumes the exact source-accepted E1=0RD parent at the attained score,
    with 44 normalized residual rows and all other explicit premises retained. -/
theorem raw139_from_44_at_champion
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound score) q)
    (h44 : ∀ p ∈ afterE1, Cover (WeightedBound score) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound score) (child r.1 r.2))
    (hf : Cover (WeightedBound score) p7) :
    Cover (WeightedBound score) p0 :=
  raw139_from_44 score floor_le_score h20 target_at_champion h44 ha hf

#print axioms exact_target_eq
#print axioms target_at_champion
#print axioms raw139_from_44_at_champion
end BB6.Agent3Raw139E1ZeroRD44
