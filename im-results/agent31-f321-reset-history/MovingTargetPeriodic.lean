import MovingTargetVirtualExact

/-! Exact dyadic periodicity of the finite virtual inverse test.
The result turns finite computation on residue representatives into an
all-parameter necessary condition. No root simulation is used. -/

namespace BB6.Agent31F321MovingTarget
open BB6
open BB6.Agent31F321Density
set_option maxHeartbeats 1000000

private theorem phase_shift (m x y u v : Nat) :
    phaseB (x+2*m*u) (y+2*m*v)=phaseB x y := by
  have hx : 2*m*u=2*(m*u) := by ac_rfl
  have hy : 2*m*v=2*(m*v) := by ac_rfl
  have hs : (x+2*m*u+(y+2*m*v))%2=(x+y)%2 := by rw [hx,hy]; omega
  have ht : (y+2*m*v)%2=y%2 := by rw [hy]; omega
  unfold phaseB
  rw [hs,ht]

private theorem hguard_shift (m y v : Nat) :
    (y+2*m*v)%2=y%2 := by
  rw [show 2*m*v=2*(m*v) by ac_rfl]; omega

private theorem fguard_shift (m x u : Nat) :
    (x+4*m*u)%4=x%4 := by
  rw [show 4*m*u=4*(m*u) by ac_rfl]; omega

private theorem high_shift (m x y u v : Nat) :
    x+2*m*u+(y+2*m*v)/2+7 =
      x+y/2+7+m*(2*u+v) ∧
    (y+2*m*v)/2=y/2+m*v := by
  have hx : 2*m*u=2*(m*u) := by ac_rfl
  have hy : 2*m*v=2*(m*v) := by ac_rfl
  have h : m*(2*u+v)=2*(m*u)+m*v := by
    rw [Nat.mul_add,show m*(2*u)=2*(m*u) by ac_rfl]
  rw [hx,hy,h]
  omega

private theorem far_shift (m x y u v : Nat) :
    (x+4*m*u)/4=x/4+m*u ∧
    y+4*m*v+3*((x+4*m*u)/4)+42 =
      y+3*(x/4)+42+m*(4*v+3*u) := by
  have hx : 4*m*u=4*(m*u) := by ac_rfl
  have hy : 4*m*v=4*(m*v) := by ac_rfl
  have h : m*(4*v+3*u)=4*(m*v)+3*(m*u) := by
    rw [Nat.mul_add,show m*(4*v)=4*(m*v) by ac_rfl,
      show m*(3*u)=3*(m*u) by ac_rfl]
  rw [hx,hy,h]
  omega

private theorem pd (n : Nat) : 2^(n+1)=2*2^n := by
  rw [Nat.pow_succ,Nat.mul_comm]
private theorem pq (n : Nat) : 2^(n+2)=4*2^n := by
  rw [show n+2=(n+1)+1 by omega,pd,pd]
  omega

/-- A universal modulus for the exact Boolean inverse test, including the
    one-digit overshoot at the final Far. -/
theorem accept_shift (n x y u v : Nat) :
    accept n (x+2^(n+2)*u) (y+2^(n+2)*v)=accept n x y := by
  cases n with
  | zero =>
    change phaseB (x+2*2*u) (y+2*2*v)=phaseB x y
    exact phase_shift 2 x y u v
  | succ n =>
    cases n with
    | zero =>
      change accept 1 (x+8*u) (y+8*v)=accept 1 x y
      have hh := high_shift 4 x y u v
      have hf := far_shift 2 x y u v
      have hph := phase_shift 4 x y u v
      have hg := hguard_shift 4 y v
      have fg := fguard_shift 2 x u
      have hhph := phase_shift 2 (x+y/2+7) (y/2) (2*u+v) v
      have hfph := phase_shift 1 (x/4) (y+3*(x/4)+42) u (4*v+3*u)
      simp only [accept]
      rw [hph,hg,fg,hh.1,hh.2,hhph,hf.2,hf.1,hfph]
    | succ n =>
      have hp : 2^(n+2+2)=2*2^(n+1+2) := by
        rw [show n+2+2=(n+1+2)+1 by omega,pd]
      have hq : 2^(n+2+2)=4*2^(n+2) := by
        rw [show n+2+2=(n+2)+2 by omega,pq]
      have hph : phaseB (x+2^(n+2+2)*u) (y+2^(n+2+2)*v)=phaseB x y := by
        rw [hp,phase_shift]
      have hg : (y+2^(n+2+2)*v)%2=y%2 := by rw [hp,hguard_shift]
      have fg : (x+2^(n+2+2)*u)%4=x%4 := by rw [hq,fguard_shift]
      have hh := high_shift (2^(n+1+2)) x y u v
      have hf := far_shift (2^(n+2)) x y u v
      have hhr :
          accept (n+1) (x+2^(n+2+2)*u+(y+2^(n+2+2)*v)/2+7)
            ((y+2^(n+2+2)*v)/2)=accept (n+1) (x+y/2+7) (y/2) := by
        rw [hp,hh.1,hh.2]
        exact accept_shift (n+1) (x+y/2+7) (y/2) (2*u+v) v
      have hfr :
          accept n ((x+2^(n+2+2)*u)/4)
            (y+2^(n+2+2)*v+3*((x+2^(n+2+2)*u)/4)+42)=
          accept n (x/4) (y+3*(x/4)+42) := by
        rw [hq,hf.2,hf.1]
        exact accept_shift n (x/4) (y+3*(x/4)+42) u (4*v+3*u)
      simp only [accept]
      rw [hph,hg,fg,hhr,hfr]
termination_by n
decreasing_by all_goals omega

/-- Exact periodicity of all producer tests in k and s, separately or jointly.
The period 2^(L+1) is universal; particular words often admit less. -/
theorem producer_shift (L k s u v : Nat) :
    accept L (42*(k+2^(L+1)*u)+44)
      (126*(k+2^(L+1)*u)+146+14*(s+2^(L+1)*v)) =
    accept L (42*k+44) (126*k+146+14*s) := by
  have hp : 2^(L+2)=2*2^(L+1) := pd (L+1)
  have hmul (a m b : Nat) : (2*a)*(m*b)=(2*m)*(a*b) := by ac_rfl
  have h42 : 42*(2^(L+1)*u)=2*2^(L+1)*(21*u) :=
    hmul 21 (2^(L+1)) u
  have h126 : 126*(2^(L+1)*u)=2*2^(L+1)*(63*u) :=
    hmul 63 (2^(L+1)) u
  have h14 : 14*(2^(L+1)*v)=2*2^(L+1)*(7*v) :=
    hmul 7 (2^(L+1)) v
  have hx : 42*(k+2^(L+1)*u)+44 =
      42*k+44+2^(L+2)*(21*u) := by
    rw [Nat.mul_add,hp,h42]
    omega
  have hy : 126*(k+2^(L+1)*u)+146+14*(s+2^(L+1)*v) =
      126*k+146+14*s+2^(L+2)*(63*u+7*v) := by
    rw [Nat.mul_add,Nat.mul_add,hp,Nat.mul_add,h126,h14]
    omega
  rw [hx,hy]
  exact accept_shift L _ _ _ _

#print axioms accept_shift
#print axioms producer_shift
end BB6.Agent31F321MovingTarget
