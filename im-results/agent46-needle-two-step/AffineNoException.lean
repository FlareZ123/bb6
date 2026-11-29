import AffineGapSource

namespace BB6.Agent46.AffineThreeAdic
open NeedleRotation NeedleRotation.Asymmetric

/-- The 3-adic obstruction bounds the quotient a/m in the low sector. -/
theorem quotient_of_exact_correction (r a m H j : Nat) (C t : Int)
    (hr : 0<r) (hj : j=a/m-1 ∨ j=a/m)
    (he : C=(-3)^(2*r+j)*t) (ht : t%3≠0)
    (hC : (3*C).natAbs<2^H) : a/m≤H := by
  have ht' : 1≤t.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at ht)
  have hpow : 3^(2*r+j)≤C.natAbs := by
    rw [he,Int.natAbs_mul,Int.natAbs_pow]
    change 3^(2*r+j)≤3^(2*r+j)*t.natAbs
    simpa using Nat.mul_le_mul_left (3^(2*r+j)) ht'
  rw [Int.natAbs_mul] at hC
  change 3*C.natAbs<2^H at hC
  have h2 : 2^(2*r+j)≤3^(2*r+j) := Nat.pow_le_pow_left (by decide) _
  have hlt : 2*r+j<H := by
    by_cases h : 2*r+j<H
    · exact h
    · have hh := Nat.pow_le_pow_right (by decide : 0<2) (show H≤2*r+j by omega)
      omega
  omega

/-- A coefficient-height hypothesis eliminates all large exceptional indices
    except when the accumulated valuation is a multiple of 2r or 2r+1. -/
theorem source_gap_cutoff
    (r a P b q w L x H₂ H₃ : Nat) (d : Int)
    (hr : 0<r) (ha : 0<a) (hx : 0<x)
    (hL : L%2=1) (hd : d%2=0)
    (hP : ((2:Int)^a+3)*(P:Int)+(3:Int)^(2*r)=((2:Int)^a)^(2*r))
    (hb : 2*(L:Int)*(b:Int)=(2:Int)^x*2^a*(P:Int)+d)
    (hp : b=(2^(w+1)+3)*q+3*2^w+w+3)
    (hmid : (d+(L:Int)*(5-2*((w+1:Nat):Int))-(2:Int)^x*3^(2*r)).natAbs<2^H₂)
    (hconst : (3*(d+(L:Int)*(5-2*((w+1:Nat):Int)))).natAbs<2^H₃)
    (hheight : (H₃+2)*((2*r+1)*gapBudget r H₂ H₃ (H₃+1)+x)≤a) :
    5*((w+1)*(w+1))≤5*(x+1+H₂+H₃+22)*(w+1)+8*((2*r+1)*a+a) ∨
      (2*r)∣x ∨ (2*r+1)∣x := by
  let m:=w+1
  let c: Int:=2^x
  let C: Int:=d+(L:Int)*(5-2*(m:Int))
  let J:=H₃+1
  have hm : 0<m := by dsimp [m]; omega
  by_cases hq : 5*(m*m)≤5*(x+1+H₂+H₃+22)*m+8*((2*r+1)*a+a)
  · exact Or.inl hq
  right
  have hw : width m ((2*r+1)*a) (x+1)+width m a H₂+width m 0 H₃<m := by
    by_cases h : m≤width m ((2*r+1)*a) (x+1)+width m a H₂+width m 0 H₃
    · exact False.elim (hq (width_quadratic m ((2*r+1)*a) a (x+1) H₂ H₃ hm h))
    · omega
  have hJ : a/m≤J := by
    by_cases hlo : 2*m≤a
    · obtain ⟨j,hj,t,he,ht⟩ := source_low_large_correction r a P b q w L x H₂ H₃ d hr hP hb hp hlo hmid hconst hw
      have h := quotient_of_exact_correction r a m H₃ j C t hr hj he ht hconst
      dsimp [J]; omega
    · have hh : a/m<2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      dsimp [J]; omega
  have hlarge : (2*r+1)*gapBudget r H₂ H₃ J+x<m := by
    have h := (Nat.div_lt_iff_lt_mul hm).mp (show a/m<J+1 by omega)
    have hheight' : (J+1)*((2*r+1)*gapBudget r H₂ H₃ J+x)≤a := hheight
    by_cases hsmall : (2*r+1)*gapBudget r H₂ H₃ J+x<m
    · exact hsmall
    · have hh := Nat.mul_le_mul_left (J+1) (show m≤(2*r+1)*gapBudget r H₂ H₃ J+x by omega)
      omega
  have hInt : (b:Int)=((2:Int)^m+3)*(q:Int)+3*(2:Int)^w+(w:Int)+3 := by dsimp [m]; exact_mod_cast hp
  have hpowInt : (2:Int)^m=2*(2:Int)^w := by dsimp [m]; rw [Int.pow_succ,Int.mul_comm]
  have hdiv : denominator m∣2*(b:Int)+5-2*(m:Int) := by
    refine ⟨2*(q:Int)+3,?_⟩
    unfold denominator
    dsimp [m] at *
    grind
  have hdiv0 : denominator m∣c*2^a*(P:Int)+C := by
    have hh : denominator m∣(L:Int)*(2*(b:Int)+5-2*(m:Int)) := Int.dvd_mul_of_dvd_right hdiv
    have he : c*2^a*(P:Int)+C=(L:Int)*(2*(b:Int)+5-2*(m:Int)) := by dsimp [c,C]; grind
    rwa [he]
  have hdiv3 : denominator m∣value [(c,(2*r+1)*a),(C-c*3^(2*r),a),(3*C,0)] := by
    have hh : denominator m∣((2:Int)^a+3)*(c*2^a*(P:Int)+C) := Int.dvd_mul_of_dvd_right hdiv0
    have hepow : (2:Int)^((2*r+1)*a)=((2:Int)^a)^(2*r)*(2:Int)^a := by
      rw [Nat.add_mul,Nat.one_mul,Int.pow_add,Nat.mul_comm (2*r),Int.pow_mul]
    have heA : ((2:Int)^a+3)*(c*2^a*(P:Int)+C)=value [(c,(2*r+1)*a),(C-c*3^(2*r),a),(3*C,0)] := by
      simp only [value,Int.pow_zero,Int.mul_one,Int.add_zero,hepow]
      grind
    rwa [←heA]
  have hLi : (L:Int)%2=1 := by exact_mod_cast hL
  have hodd : C%2=1 := by
    dsimp [C]
    rw [Int.add_emod,hd,Int.mul_emod,hLi,Int.sub_emod,Int.mul_emod]
    simp
  have hres := gap_resonance r a m x H₂ H₃ J ((3:Int)^(2*r)) C hm hx hodd hJ hmid hconst hw hlarge hdiv3
  rcases hres with hda|hh
  · exfalso
    have hB : 4*r*(J+1)+2≤gapBudget r H₂ H₃ J := by unfold gapBudget; grind
    have hB' : H₃+2≤gapBudget r H₂ H₃ J := by unfold gapBudget; omega
    have hB2 : gapBudget r H₂ H₃ J≤(2*r+1)*gapBudget r H₂ H₃ J := by
      simpa using Nat.mul_le_mul_right (gapBudget r H₂ H₃ J) (show 1≤2*r+1 by omega)
    exact divisor_a_impossible r a m P x H₃ J C hm ha hJ hodd hconst (by omega) (by omega) hP hdiv0 hda
  · exact hh

#print axioms quotient_of_exact_correction
#print axioms source_gap_cutoff
end BB6.Agent46.AffineThreeAdic
