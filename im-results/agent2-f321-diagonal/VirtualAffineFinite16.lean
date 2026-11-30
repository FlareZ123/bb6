import VirtualAffineCheck

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321Density
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel evaluation of the symbolic checker over the whole interval. -/
theorem first65536_checked : safe 128 0 65536 (initial 0)=true := by
  decide +kernel

theorem first65536_farOne_unreachable {k A t : Nat} (hk : k<65536)
    (hA : 7*A+42*k+58=2^(24*k+25)) :
    ¬ CounterReach 1 1 t A (3*A+1) :=
  interval_farOne_unreachable first65536_checked (Nat.zero_le k) hk hA

#print axioms first65536_checked
#print axioms first65536_farOne_unreachable

end BB6.Agent2VirtualRay
