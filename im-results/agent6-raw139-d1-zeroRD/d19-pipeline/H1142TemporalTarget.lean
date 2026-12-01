import H1142TemporalJoined
import H1142TemporalBridge

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent6H1142

/-- The outstanding H1142 obligation is now a single blank-ray language
closure problem with a fixed transient and a periodic family of requests.
The authentic seed reachability premise is provided by originalSeed_reached
in H1142RightSeed; the new proof does not duplicate that replay. -/
theorem never_of_temporal_target {L : List Pair → Prop}
    (hc : BlankClosed L) (hl : ∀ n, L (blankPre++scriptRep blankLoop n))
    (hreach : ∃ z, zrun p 51622 start = some z ∧ embed (temporalBase temporalSeedBits z.h) = embed z)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_temporal_seed hc temporalSeedBits (by decide +kernel) 11 _ hreach m hm
  intro n
  exact ⟨_,hl n,seed_temporal_prefix n⟩

#print axioms never_of_temporal_target
end BB6.Agent6H1142.Interaction
