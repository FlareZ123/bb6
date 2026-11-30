import Raw139E1OneRB43
import Raw139E1ZeroRD44Champion

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent3Raw139E1OneRB43
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6ChampionArithmetic
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified20Finite
open BB6.Agent3Raw139E1ZeroRD44

/-- The already accepted RD Cover is consumed at the attained score.
    Only the entire RB Cover (at its small common bound) remains as a
    separate E1 premise. All 43 complementary rows are retained. -/
theorem raw139_from_43_at_champion_of_RB
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound (proposedTM63Moves + 7)) q)
    (hRB : Cover (WeightedBound 1048576) targetRB)
    (h43 : ∀ p ∈ afterE1RB, Cover (WeightedBound (proposedTM63Moves + 7)) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound (proposedTM63Moves + 7)) (child r.1 r.2))
    (hf : Cover (WeightedBound (proposedTM63Moves + 7)) p7) :
    Cover (WeightedBound (proposedTM63Moves + 7)) p0 :=
  raw139_from_43_smallRB (proposedTM63Moves + 7) floor_le_score
    h20 target_at_champion hRB h43 ha hf

#print axioms raw139_from_43_at_champion_of_RB
end BB6.Agent3Raw139E1OneRB43
