import Raw54NextLCResidualLedger
import Raw54PackedLastCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.LCResidualClosed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent8Raw54.OneRDGraft
open BB6.Agent8Raw54.NextLCResidualLedger

/-- Exact twelve-slot transport of the packed last residual into the frozen ledger. -/
theorem lastCovered : Cover (WeightedBound 100000) NextLCResidualLedger.last :=
  transportCover (q := Packed.Last.p) (Nat.le_refl 100000) (by decide +kernel)
    (Packed.Last.covered 100000)

theorem covered : CoveredKeys 100000 NextLCResidualLedger.keys :=
  NextLCResidualLedger.coveredWith lastCovered

#print axioms lastCovered
#print axioms covered
end BB6.Agent8Raw54.LCResidualClosed
