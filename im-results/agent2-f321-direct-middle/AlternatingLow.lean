import AlternatingInverse
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

def anchorLow (k c h r b : Nat) : Nat :=
  42*k+44+7*(c+3+h+6*r+b)

/-- No odd denominator appears in the low congruence: it follows
directly from the conserved shifted sum. -/
theorem low_balance {k A c h r b u z U : Nat}
    (hu : 7*U+42*k+44=16*P k)
    (hp : A+c+3+h=u+2^h*(c+3))
    (hf : 2^h*(c+3)+6*r+u=4^r*u+z)
    (hs : U+2^b*z=4^r*u+z+b) :
    7*A+anchorLow k c h r b=16*P k+7*(2^b*z) := by
  unfold anchorLow
  omega

theorem anchor_low {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) :
    b≤M k ∧ 2^M k≤A ∧
      ∃ q, 7*A+anchorLow k c h r b=2^b*q := by
  obtain ⟨hc,hh,hr,hb,hA,a0,d0,a1,d1,a,d,hH,hF,hB,hlo,hhi,hT,hphase⟩ := hs
  obtain ⟨hbm,hrm,hshape,_⟩ :=
    source_alternating_budget ht hc hr hb hH hF hB hT hlo hhi (j:=k+1)
      (by have hp := Nat.lt_two_pow_self (n:=k+1); omega)
  obtain ⟨hw,hs0⟩ := hH.balances
  obtain ⟨hu,hs1⟩ := hF.balances
  obtain ⟨hv,hs2⟩ := hB.balances
  have hU : 7*(a+2)+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have hpre : A+c+3+h=(a0+2)+2^h*(c+3) := by omega
  have hfar : 2^h*(c+3)+6*r+(a0+2)=4^r*(a0+2)+(d1+3) := by omega
  have hsum : (a+2)+2^b*(d1+3)=4^r*(a0+2)+(d1+3)+b := by omega
  have he := low_balance hU hpre hfar hsum
  have hhm : M k≤h := by rcases hshape with ⟨_,h|h⟩|⟨_,h⟩ <;> omega
  have hhmax : h≤M k+1 := by rcases hshape with ⟨_,h|h⟩|⟨_,h⟩ <;> omega
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hhm
  have hW := Nat.mul_le_mul hpow (show 4≤c+3 by omega)
  have hsmall : M k+6≤2^M k := by
    have h := Nat.lt_two_pow_self (n:=M k-3)
    have hM : 21≤M k := by unfold M; omega
    have hpow : 2^M k=2^(M k-3)*8 := by
      calc
        2^M k=2^((M k-3)+3) := by congr 1 <;> omega
        _ = _ := by rw [Nat.pow_add]
    rw [hpow]
    have hp := Nat.two_pow_pos (M k-3)
    omega
  have hbig : 2^M k≤A := by omega
  have hpow' : 2^M k=2^b*2^(M k-b) := by
    rw [←Nat.pow_add]; congr 1 <;> omega
  unfold P at he
  rw [hpow'] at he
  refine ⟨hbm,hbig,16*2^(M k-b)+7*(d1+3),?_⟩
  rw [he]
  simp only [Nat.mul_add]
  ac_rfl

#print axioms anchor_low
end BB6.Agent2F321AlternatingBudget
