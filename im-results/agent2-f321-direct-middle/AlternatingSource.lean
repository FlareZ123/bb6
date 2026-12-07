import MonotoneFeeder
import ProductBudget
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

/-- Literal source blocks, with an arbitrary nonempty Far block and
nonempty trailing High block, feeding the initial dangerous anchor.
The bounds are independent of whether the predecessor anchor is reachable. -/
theorem source_alternating_budget
    {k A c h r b T a0 d0 a1 d1 a d j : Nat}
    (ht : Target k T) (hc : c=1∨c=2)
    (hr : 0<r) (hb : 0<b)
    (hh : Highs h (A-2) c a0 d0)
    (hf : Fars r a0 d0 a1 d1)
    (hbpath : Highs b a1 d1 a d)
    (hT : T=4*(a+2)) (hlo : a<d) (hhi : d<3*a+1)
    (hj : k+1≤2^j) :
    b≤M k ∧ 2*r≤M k+2 ∧
      ((c=1 ∧ (h=M k ∨ h=M k+1)) ∨ (c=2 ∧ h=M k)) ∧
      2*b<M k+18+j := by
  obtain ⟨hw,_⟩ := hh.balances
  obtain ⟨hu,hsf⟩ := hf.balances
  obtain ⟨hv,hsb⟩ := hbpath.balances
  have hd1 : 1≤d1 := by cases hf <;> omega
  have hU : 7*(a+2)+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have hsum : (a+2)+(d+3)=4^r*(a0+2)+(d1+3)+b := by omega
  have hfar : (d0+3)+6*r+(a0+2)=4^r*(a0+2)+(d1+3) := by omega
  have hlo' : (a+2)+2≤d+3 := by omega
  have hhi' : (d+3)+2<3*(a+2) := by omega
  obtain ⟨hbM,hrM,hsh⟩ := leading_scale hc hr hb (by omega : 2≤a0+2)
    (by omega : 4≤d1+3) hU hlo' hhi' hw hv hsum hfar
  refine ⟨hbM,hrM,hsh,?_⟩
  exact trailing_scale hc hr hb (by omega : 2≤a0+2) (by omega : 4≤d1+3)
    hU hlo' hhi' hw hv hsum hfar hj

/-- The two individual bounds and the joint bound, all on the literal
source blocks. For the joint bound only, k must be positive. -/
theorem source_alternating_full
    {k A c h r b T a0 d0 a1 d1 a d j : Nat}
    (ht : Target k T) (hc : c=1∨c=2)
    (hr : 0<r) (hb : 0<b)
    (hh : Highs h (A-2) c a0 d0)
    (hf : Fars r a0 d0 a1 d1)
    (hbpath : Highs b a1 d1 a d)
    (hT : T=4*(a+2)) (hlo : a<d) (hhi : d<3*a+1)
    (hj : k+1≤2^j) :
    b≤M k ∧ 2*r≤M k+2 ∧
      ((c=1 ∧ (h=M k ∨ h=M k+1)) ∨ (c=2 ∧ h=M k)) ∧
      2*b<M k+18+j ∧ 4*r<M k+b+2*j+32 ∧ (1≤k → 2*r+b<M k+7) := by
  obtain ⟨hbM,hrM,hsh,hb2⟩ :=
    source_alternating_budget ht hc hr hb hh hf hbpath hT hlo hhi hj
  obtain ⟨hw,_⟩ := hh.balances
  obtain ⟨hu,hsf⟩ := hf.balances
  obtain ⟨hv,hsb⟩ := hbpath.balances
  have hd1 : 1≤d1 := by cases hf <;> omega
  have hU : 7*(a+2)+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have hsum : (a+2)+(d+3)=4^r*(a0+2)+(d1+3)+b := by omega
  have hfar : (d0+3)+6*r+(a0+2)=4^r*(a0+2)+(d1+3) := by omega
  have hlo' : (a+2)+2≤d+3 := by omega
  have hhi' : (d+3)+2<3*(a+2) := by omega
  refine ⟨hbM,hrM,hsh,hb2,?_,?_⟩
  · exact far_scale hc hr hb (by omega : 2≤a0+2) (by omega : 4≤d1+3)
      hU hlo' hhi' hw hv hsum hfar hj
  · intro hk
    exact product_scale hk hc hr hb (by omega : 2≤a0+2) (by omega : 4≤d1+3)
      hU hlo' hhi' hw hv hsum hfar

#print axioms source_alternating_budget
#print axioms source_alternating_full
end BB6.Agent2F321AlternatingBudget
