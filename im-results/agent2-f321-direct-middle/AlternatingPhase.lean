import OneTailArithmetic
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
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

private theorem two_mod3_even {n : Nat} (hn : n%2=0) : 2^n%3=1 := by
  have he : n=2*(n/2) := by omega
  rw [he,Nat.pow_mul,show (2:Nat)^2=4 by decide,four_mod3]

private theorem two_mod3_odd {n : Nat} (hn : n%2=1) : 2^n%3=2 := by
  have he : n=2*(n/2)+1 := by omega
  rw [he,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,show (2:Nat)^2=4 by decide,four_mod3]

private theorem phase_calculation {k A c h r b u z U : Nat}
    (hc : c=1∨c=2) (ha : A%2=0) (hb : 0<b)
    (hshape : (c=1∧(h=M k∨h=M k+1))∨(c=2∧h=M k))
    (hU2 : U%2=0) (hU3 : U%3=0)
    (hbalance : A+c+3+h+6*r+b=U+2^b*z)
    (hfar : 2^h*(c+3)+6*r+u=4^r*u+z) :
    (c=1 ∧ h=M k ∧ b%2=1 ∧ (A+b)%3=0) ∨
    (c=1 ∧ h=M k+1 ∧ b%2=0 ∧ (A+b)%3=2) ∨
    (c=2 ∧ h=M k ∧ b%2=0 ∧ (A+b)%3=2) := by
  have hV2 : (2^b*z)%2=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
    rw [hj,Nat.pow_add,show (2:Nat)^1=2 by decide,Nat.mul_assoc]
    omega
  have hRmod := four_mod3 r
  have hRu : (4^r*u)%3=u%3 := by rw [Nat.mul_mod,hRmod,Nat.one_mul,Nat.mod_mod]
  have hzmod : z%3=(2^h*(c+3))%3 := by omega
  have hVmod : (2^b*z)%3=(2^(h+b)*(c+3))%3 := by
    rw [Nat.mul_mod (2^b) z 3,hzmod,←Nat.mul_mod,Nat.pow_add,
      show 2^b*(2^h*(c+3))=2^h*2^b*(c+3) by ac_rfl]
  have hm2 : M k%2=1 := by unfold M; omega
  have hm3 : M k%3=0 := by unfold M; omega
  have hV3 : (2^b*z)%3=1 := by
    rcases hc with rfl | rfl
    · have hpar : (h+b)%2=0 := by omega
      rw [hVmod,Nat.mul_mod,two_mod3_even hpar]
    · have hpar : (h+b)%2=1 := by omega
      rw [hVmod,Nat.mul_mod,two_mod3_odd hpar]
  rcases hshape with ⟨hc,he|he⟩ | ⟨hc,he⟩ <;> omega

/-- Every even incoming anchor forces one of three phase/length
congruence families. This uses the authentic anchor parity only,
not bounded virtual depth. -/
theorem even_anchor_phases {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (ha : A%2=0) :
    (c=1 ∧ h=M k ∧ b%2=1 ∧ (A+b)%3=0) ∨
    (c=1 ∧ h=M k+1 ∧ b%2=0 ∧ (A+b)%3=2) ∨
    (c=2 ∧ h=M k ∧ b%2=0 ∧ (A+b)%3=2) := by
  obtain ⟨hc,hh,hr,hb,hA,u,z,U,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩ :=
    hfh_source_iff.mpr hs
  obtain ⟨a0,d0,a1,d1,a,d,hH,hF,hB,hl,hh',hT',hp⟩ := hs.2.2.2.2.2
  obtain ⟨hbm,hrm,hshape,_⟩ :=
    source_alternating_budget ht hc hr hb hH hF hB hT' hl hh' (j:=k+1)
      (by have hp := Nat.lt_two_pow_self (n:=k+1); omega)
  have htarget : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have hU2 : U%2=0 := by omega
  have hP3 := power_mod3 k
  have hU3 : U%3=0 := by omega
  have hbalance : A+c+3+h+6*r+b=U+2^b*z := by omega
  exact phase_calculation hc ha hb hshape hU2 hU3 hbalance hfar

/-- At three or more trailing Highs the inexpensive low balance
determines the exact incoming mod-8 class. -/
theorem long_tail_mod8 {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (hb : 3≤b) :
    A%8=anchorLow k c h r b%8 := by
  obtain ⟨_,_,q,hq⟩ := anchor_low ht hs
  have hm := dyadic_mod8 hb
  have hh : (2^b*q)%8=0 := by rw [Nat.mul_mod,hm,Nat.zero_mul]
  omega

#print axioms even_anchor_phases
#print axioms long_tail_mod8

end BB6.Agent2F321AlternatingBudget
