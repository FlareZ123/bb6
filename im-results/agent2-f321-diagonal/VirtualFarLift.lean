import MovingTargetVirtualExact
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2VirtualFarLift
open BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density

/-- Prepend an exact F block using its multiplicative first-coordinate
    and additive sum identities. This draft needs local/source compilation. -/
theorem far_block_prepend (j : Nat) {n x y u v : Nat}
    (hx : u = 4^j*x) (hs : v+u+42*j=y+x)
    (hex : x%2=0) (hev : v%2=0) (hc : Cross n x y) :
    Cross (n+2*j) u v := by
  induction j generalizing u v with
  | zero =>
    simp at hx hs ⊢
    subst u
    have hv : v=y := by omega
    subst v
    exact hc
  | succ j ih =>
    have hu : u=4*(4^j*x) := by
      rw [hx,Nat.pow_succ]
      ac_rfl
    have hdiv : u/4=4^j*x := by omega
    have h4 : u%4=0 := by omega
    have hhalf : (u/4)%2=0 := by
      rw [hdiv,Nat.mul_mod,hex]
      simp
    have hsum : (v+3*(u/4)+42)+(u/4)+42*j=y+x := by omega
    have hve : (v+3*(u/4)+42)%2=0 := by omega
    have ht := ih hdiv hsum hve
    have hp : VPhase u v := fun _ => hev
    have h' := Cross.far hp h4 ht
    have he : n+2*(j+1) = (n+2*j)+2 := by omega
    rw [he]
    exact h'

/-- The arithmetic lift is stated without truncated subtraction or
    division; callers supply the two exact affine identities. -/
theorem lifted_producer_requires_cross {j k b s s0 A D t : Nat}
    (hx : 42*b+44=4^j*(42*k+44))
    (hs : (126*b+146+14*s0)+(42*b+44)+42*j =
      (126*k+146+14*s)+(42*k+44))
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D)
    (hr : CounterReach 1 1 t A D) :
    Cross (24*k+18+2*j) (42*b+44) (126*b+146+14*s0) := by
  exact far_block_prepend j hx hs (by omega) (by omega)
    (dangerous_cross hA hD hlo hr)

theorem lifted_producer_excluded {j k b s s0 A D t : Nat}
    (hx : 42*b+44=4^j*(42*k+44))
    (hs : (126*b+146+14*s0)+(42*b+44)+42*j =
      (126*k+146+14*s)+(42*k+44))
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D)
    (hbad : ¬ Cross (24*k+18+2*j) (42*b+44) (126*b+146+14*s0)) :
    ¬ CounterReach 1 1 t A D := by
  intro hr
  exact hbad (lifted_producer_requires_cross hx hs hA hD hlo hr)

#print axioms far_block_prepend
#print axioms lifted_producer_requires_cross
#print axioms lifted_producer_excluded
end BB6.Agent2VirtualFarLift
