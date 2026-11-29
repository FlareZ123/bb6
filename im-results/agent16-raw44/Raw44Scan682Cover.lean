import Raw44Scan682Trace
import ZipThreeHoleAudit

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace BB6Coverage.Agent35.Raw44Scan682
open BB6Coverage BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot

/-- No zero-writing incoming edge to A, even after F1 is filled by halt. -/
theorem delaySet : possibleDelays (refine table (5,true) none) 0 = [0] := by
  decide +kernel

/-- All completions of the one-hole literal have weighted halting score at
    most 17,234,061. The bound includes the halt query, and the exact
    possible-delay set is [0]. -/
theorem cover : Cover (WeightedBound 17234061) table := by
  cases h : knownRun table 17234060 with
  | none =>
    have H := exactQuery
    simp [h] at H
  | some c =>
    have hs : readSlot c = (5,true) := by simpa [h] using exactQuery
    have hf : table initialSlot = some (some ⟨true,true,1⟩) := by decide
    have hh : table (5,true) = none := by decide
    have hrest : restOK table (5,true) = true := by decide
    have hw : weightOK table (5,true) 17234060 17234061 = true := by decide
    apply Cover.leaf
    exact (WeightedTNFCertificate.lastHole hf (support6 table) (by decide) h
      (by simpa [hs] using hh)
      (by simpa [hs] using restOK_sound table (5,true) hrest)
      (by simpa [hs] using weightOK_sound table (5,true) 17234060 17234061 hw)).sound

theorem safe : ∀ m, compatible table m → WeightedBound 17234061 m := cover.sound

#print axioms delaySet
#print axioms cover
#print axioms safe
end BB6Coverage.Agent35.Raw44Scan682
