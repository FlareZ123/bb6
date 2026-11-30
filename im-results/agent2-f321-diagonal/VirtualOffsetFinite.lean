import VirtualOffsetCheck

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321Density
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first16_offsets_checked :
    allBelow 16 (fun j => safe 128 0 65536 (offsetInitial 0 (3*j)))=true := by
  decide +kernel

theorem first16_offsets_unreachable {k j A D t : Nat}
    (hk : k<65536) (hj : j<16)
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*(3*j)=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D :=
  offset_rectangle_unreachable first16_offsets_checked (Nat.zero_le k) hk hj hA hD hlo

#print axioms first16_offsets_unreachable
end BB6.Agent2VirtualRay
