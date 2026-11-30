import VirtualFarLift
import VirtualDepthBound

namespace BB6.Agent2VirtualFarLift
open BB6.Agent2VirtualRay
open BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- All-time source exclusion from a checked uniform depth bound and exact
    arithmetic prefix, even when the target offset is much larger than s0. -/
theorem lift_depth_excludes {bound fuel hi j k b s s0 A D t : Nat}
    (hcheck : safeDepth bound fuel 0 hi (offsetInitial 0 s0)=true)
    (hb : b<hi) (hlarge : bound≤24*k+18+2*j)
    (hx : 42*b+44=4^j*(42*k+44))
    (hs : (126*b+146+14*s0)+(42*b+44)+42*j =
      (126*k+146+14*s)+(42*k+44))
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D := by
  intro hr
  have hc := lifted_producer_requires_cross hx hs hA hD hlo hr
  have hlt := offset_depth_lt hcheck (Nat.zero_le b) hb hc
  omega

/-- Kernel-evaluated affine tree: no crossing of weight 52. -/
theorem first65536_uniform : safeDepth 52 128 0 65536 (offsetInitial 0 0)=true := by
  decide +kernel

/-- One complete positive-offset affine family, inherited from FarOne
    rather than replayed at its own large offset. -/
theorem lift_F3_unreachable {k A D t : Nat}
    (hk0 : 2≤k) (hk1 : k≤1022)
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*(756*k+801)=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D := by
  apply lift_depth_excludes (j:=3) (b:=64*k+66) (s0:=0)
    first65536_uniform (by omega) (by omega) _ _ hA hD hlo
  · rw [show (4:Nat)^3=64 by decide]
    omega
  · omega

/-- A second affine family requiring a six-F virtual prefix. -/
theorem lift_F6_unreachable {k A D t : Nat}
    (hk0 : 1≤k) (hk1 : k≤14)
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*(49140*k+51498)=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D := by
  apply lift_depth_excludes (j:=6) (b:=4096*k+4290) (s0:=0)
    first65536_uniform (by omega) (by omega) _ _ hA hD hlo
  · clear hk0 hk1 hA hD hlo
    rw [show (4:Nat)^6=4096 by decide]
    simp [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  · clear hk0 hk1 hA hD hlo
    simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_zero, Nat.add_zero]
    omega

#print axioms lift_depth_excludes
#print axioms first65536_uniform
#print axioms lift_F3_unreachable
#print axioms lift_F6_unreachable
end BB6.Agent2VirtualFarLift
