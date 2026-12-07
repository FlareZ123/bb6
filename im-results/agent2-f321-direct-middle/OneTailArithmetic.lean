import AlternatingResidue
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

private theorem dyadic_mod8 {n : Nat} (hn : 3≤n) : 2^n%8=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj,Nat.pow_add,show (2:Nat)^3=8 by decide]
  omega

private theorem four_mod4 {r : Nat} (hr : 0<r) : 4^r%4=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤r by omega)
  rw [hj,Nat.pow_add,show (4:Nat)^1=4 by decide]
  omega

private theorem four_mod3 (r : Nat) : 4^r%3=1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem power_mod3 (k : Nat) : P k%3=2 := by
  unfold P M
  have he : 24*k+21=2*(12*k+10)+1 := by omega
  rw [he,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,show (2:Nat)^2=4 by decide,four_mod3]

theorem one_tail_mod8 {k A c T e h r : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 1) :
    (A+c+3+h+42*k+44+7+42*r)%8=(42*r*2)%8 := by
  obtain ⟨Q,hQ⟩ := denominator_balance ht hs
  have hr : 0<r := hs.2.2.1
  have hd : denom r 1%8=7 := by
    unfold denom
    have hpos : 1≤4^r := Nat.pow_pos (by decide)
    have hmod := four_mod4 hr
    rw [show (2:Nat)^1=2 by decide]
    omega
  have hm : 2^M k%8=0 := dyadic_mod8 (by unfold M; omega)
  have hd7 : (7*denom r 1)%8=1 := by omega
  have ha : (7*denom r 1*A)%8=A%8 := by
    rw [Nat.mul_mod,hd7,Nat.one_mul,Nat.mod_mod]
  have hh : (7*denom r 1*(c+3+h))%8=(c+3+h)%8 := by
    rw [Nat.mul_mod,hd7,Nat.one_mul,Nat.mod_mod]
  have hP : (2^M k*Q)%8=0 := by
    rw [Nat.mul_mod,hm,Nat.zero_mul]
  unfold congrLow at hQ
  rw [show (2:Nat)^1=2 by decide] at hQ
  omega

theorem one_tail_mod3 {k A T e r : Nat}
    (ht : Target k T) (hs : SourceHFHM A 1 T e (M k) r 1) :
    A%3=2 := by
  obtain ⟨hc,hh,hr,hb,hA,u,z,U,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩ :=
    hfh_source_iff.mpr hs
  have htarget : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have hmod := power_mod3 k
  have hUmod : U%3=0 := by omega
  have hWmod : (2^M k*(1+3))%3=2 := by
    change (P k*4)%3=2
    rw [Nat.mul_mod,hmod]
  have hRmod := four_mod3 r
  have hpos : 1≤4^r := Nat.pow_pos (by decide)
  have hden : denom r 1%3=1 := by
    unfold denom
    rw [show (2:Nat)^1=2 by decide]
    omega
  have he := eliminate_u (T:=2^1) (R:=4^r) (by decide) hpos rfl hfar hsum
  change denom r 1*u+1=U+(2^1-1)*(2^M k*(1+3)+6*r) at he
  have hdu : (denom r 1*u)%3=u%3 := by
    rw [Nat.mul_mod,hden,Nat.one_mul,Nat.mod_mod]
  rw [show (2:Nat)^1-1=1 by decide,Nat.one_mul] at he
  have hm' : M k%3=0 := by unfold M; omega
  omega

#print axioms one_tail_mod8
#print axioms one_tail_mod3
end BB6.Agent2F321AlternatingBudget
