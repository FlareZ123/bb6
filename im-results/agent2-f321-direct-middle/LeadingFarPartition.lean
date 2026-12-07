import GeneralTailSource
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

private theorem scale_guard (k : Nat) : 100*(M k+1)<P k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm : M (k+1)=M k+24 := by simp [M]; omega
    unfold P at *
    rw [hm,Nat.pow_add,show (2:Nat)^24=16777216 by decide]
    unfold M at *
    omega

/-- The small leading scale 4P cannot support two consecutive Far
moves before the final Middle. This uses the actual Middle guard,
not a modular relaxation. -/
theorem small_leading_single_far {k b r u z U V : Nat}
    (hr : 0<r) (hbM : b≤M k) (hrM : 2*r≤M k+2)
    (hU : 7*U+42*k+44=16*P k)
    (hlo : U+2≤V)
    (hs : U+V=4^r*u+z+b)
    (hf : 4*P k+6*r+u=4^r*u+z) : r=1 := by
  by_cases h : r=1
  · exact h
  exfalso
  have hR : 16≤4^r := by
    have hh := Nat.pow_le_pow_right (by decide : 0<4) (show 2≤r by omega)
    exact hh
  have h16 := Nat.mul_le_mul_right u hR
  change 16*u≤4^r*u at h16
  have hlarge := scale_guard k
  unfold M at hlarge hbM hrM
  omega

/-- The large leading scale 8P cannot feed Middle through only one
Far letter, for any nonempty trailing High block. -/
theorem large_leading_multiple_far {k b r u z U V : Nat}
    (hr : 0<r) (hb : 0<b)
    (hU : 7*U+42*k+44=16*P k)
    (hhi : V+2<3*U) (hv : V=2^b*z)
    (hs : U+V=4^r*u+z+b)
    (hf : 8*P k+6*r+u=4^r*u+z) : 2≤r := by
  by_cases h : 2≤r
  · exact h
  exfalso
  have hr' : r=1 := by omega
  rw [hr',show (4:Nat)^1=4 by decide] at hs hf
  have hb' : 2≤2^b := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b by omega)
    exact hh
  have h2 := Nat.mul_le_mul_right z hb'
  rw [←hv] at h2
  omega

/-- The actual source guards remove entire leading-scale families
before any congruence or root predecessor analysis. -/
theorem source_leading_far_partition {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) :
    (c=1 ∧ h=M k → r=1) ∧ (c=1 ∧ h=M k+1 → 2≤r) := by
  obtain ⟨a0,d0,a1,d1,a,d,hH,hF,hB,hl,hh',hT',hp⟩ := hs.2.2.2.2.2
  obtain ⟨hbM,hrM,_,_⟩ :=
    source_alternating_budget ht hs.1 hs.2.2.1 hs.2.2.2.1
      hH hF hB hT' hl hh' (j:=k+1)
      (by have hp := Nat.lt_two_pow_self (n:=k+1); omega)
  obtain ⟨hc,hh,hr,hb,hA,u,z,U,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩ :=
    hfh_source_iff.mpr hs
  have htarget : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  constructor
  · rintro ⟨rfl,rfl⟩
    have hW : 2^M k*(1+3)=4*P k := by unfold P; omega
    rw [hW] at hfar
    exact small_leading_single_far hr hbM hrM htarget hlo hsum hfar
  · rintro ⟨rfl,rfl⟩
    have hW : 2^(M k+1)*(1+3)=8*P k := by rw [Nat.pow_succ]; unfold P; omega
    rw [hW] at hfar
    exact large_leading_multiple_far hr hb htarget hhi rfl hsum hfar

#print axioms small_leading_single_far
#print axioms large_leading_multiple_far
#print axioms source_leading_far_partition
end BB6.Agent2F321AlternatingBudget
