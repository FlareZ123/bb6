import AsymmetricResonance

namespace BB6.Agent46.AffineThreeAdic

private theorem unit_mul (x y : Int) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    (x*y)%3 ≠ 0 := by
  rw [Int.mul_emod]
  have hx' : x%3=1 ∨ x%3=2 := by omega
  have hy' : y%3=1 ∨ y%3=2 := by omega
  rcases hx' with h|h <;> rcases hy' with i|i <;> simp [h,i]

private theorem negThree_zero (k : Nat) (hk : 0<k) : ((-3:Int)^k)%3=0 := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, k=j+1 := ⟨k-1,by omega⟩
  rw [Int.pow_succ,Int.mul_emod]
  simp

/-- If both multipliers are 3-adic units, an equality with a pure power on
    one side gives the exact 3-adic exponent on the other. -/
theorem exact_three_power (k : Nat) (C U V : Int)
    (hu : U%3≠0) (hv : V%3≠0) (he : C*U=(-3)^k*V) :
    ∃ t : Int, C=(-3)^k*t ∧ t%3≠0 := by
  induction k generalizing C with
  | zero =>
    refine ⟨C,by simp,?_⟩
    intro hC
    have hh := congrArg (fun x : Int => x%3) he
    rw [Int.pow_zero,Int.one_mul,Int.mul_emod,hC] at hh
    simp at hh
    exact hv hh.symm
  | succ k ih =>
    have hz : (C*U)%3=0 := by
      rw [he,Int.mul_emod,negThree_zero (k+1) (by omega)]
      simp
    have hC : C%3=0 := by
      by_cases h : C%3=0
      · exact h
      · exfalso
        exact unit_mul C U h hu hz
    obtain ⟨d,hd⟩ := Int.dvd_of_emod_eq_zero hC
    have hnew : (-d)*U=(-3)^k*V := by
      rw [hd,Int.pow_succ] at he
      grind
    obtain ⟨t,ht,htmod⟩ := ih (-d) hnew
    refine ⟨t,?_,htmod⟩
    rw [hd,Int.pow_succ]
    grind

/-- Exact valuation forced by vanishing of a three-term rotated sparse
    sum. The signs of binary powers are immaterial; X,Y,Z are 3-adic units.
    The leading exponent is P+k+1+g, the middle exponent is P=p+1.
    The original correction C is forced to have exponent k+p. -/
theorem rotated_correction_exact (p k g : Nat) (C c X Y Z : Int)
    (hp : 0<p) (hc : c%3≠0) (hX : X%3≠0) (hY : Y%3≠0)
    (he : c*(-3)^(p+1+k+1+g)*Z +
      (C-c*(-3)^k)*(-3)^(p+1)*X + 3*C*Y = 0) :
    ∃ t : Int, C=(-3)^(k+p)*t ∧ t%3≠0 := by
  let U := Y-(-3)^p*X
  let V := c*((-3)^(g+1)*Z-X)
  have hU : U%3≠0 := by
    dsimp [U]
    rw [Int.sub_emod, Int.mul_emod, negThree_zero p hp]
    simpa [Int.emod_emod] using hY
  have hV0 : ((-3:Int)^(g+1)*Z-X)%3≠0 := by
    rw [Int.sub_emod, Int.mul_emod, negThree_zero (g+1) (by omega)]
    simp only [Int.zero_mul,Int.zero_emod,Int.zero_sub]
    omega
  have hV : V%3≠0 := unit_mul _ _ hc hV0
  have hf : (-3:Int)^(p+1+k+1+g) = (-3)^(k+p)*(-3)*(-3)^(g+1) := by
    rw [show p+1+k+1+g=(k+p)+1+(g+1) by omega,Int.pow_add,Int.pow_succ]
  have hf2 : (-3:Int)^(p+1)=(-3)^p*(-3) := Int.pow_succ _ _
  have hf3 : (-3:Int)^k*(-3)^p=(-3)^(k+p) := (Int.pow_add _ _ _).symm
  have heq : C*U=(-3)^(k+p)*V := by
    rw [hf,hf2] at he
    dsimp [U,V]
    grind
  exact exact_three_power _ _ _ _ hU hV heq


open NeedleRotation NeedleRotation.Asymmetric

private theorem two_unit (j : Nat) : ((2:Int)^j)%3≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Int.pow_succ]; exact unit_mul _ _ ih (by decide)

/-- The same asymmetric-width budget now forces an exact 3-adic correction,
    regardless of binary residue collisions. -/
theorem correction_of_width_sum
    (m a E k H₁ H₂ H₃ : Nat) (c C : Int)
    (hm : 0<m) (ha : 2*m≤a) (hE : a+(k+1)*m≤E)
    (hc3 : c%3≠0)
    (hc : c.natAbs<2^H₁)
    (hd : (C-c*(-3)^k).natAbs<2^H₂)
    (hC : (3*C).natAbs<2^H₃)
    (hsize : width m E H₁+width m a H₂+width m 0 H₃<m)
    (hdiv : denominator m ∣ value [(c,E),(C-c*(-3)^k,a),(3*C,0)]) :
    ∃ j : Nat, (j=a/m-1 ∨ j=a/m) ∧
      ∃ t : Int, C=(-3)^(k+j)*t ∧ t%3≠0 := by
  obtain ⟨h,hh,hr₁,hr₂,hr₃⟩ := exists_weighted_shift m E a _ _ _ hsize
  have h₁ := rotated_term_small m h E H₁ c hh hc hr₁
  have h₂ := rotated_term_small m h a H₂ _ hh hd hr₂
  have h₃ := rotated_term_small m h 0 H₃ _ hh hC (by simpa [Nat.mod_eq_of_lt hh] using hr₃)
  have hm2 : 2≤m := by simp [width] at hsize; omega
  have hzero := rotation_zero_of_three_small m h E a c _ _ hm2 h₁ h₂ h₃ hdiv
  let P := (a+h)/m
  let Q := (E+h)/m
  have hp : 2≤P := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hq : P+k+1≤Q := by
    have ht : a+h+(k+1)*m ≤ E+h := by omega
    have ht' := Nat.div_le_div_right (c:=m) ht
    rw [Nat.add_mul_div_right _ _ hm] at ht'
    exact ht'
  let p := P-1
  let g := Q-(P+k+1)
  have hpP : p+1=P := by dsimp [p]; omega
  have hgQ : p+1+k+1+g=Q := by dsimp [g]; omega
  have hz : c*(-3)^(p+1+k+1+g)*(2:Int)^((E+h)%m) +
      (C-c*(-3)^k)*(-3)^(p+1)*(2:Int)^((a+h)%m) + 3*C*2^h=0 := by
    simp only [rotate,List.map_cons,List.map_nil,rotateTerm,value,Int.add_zero] at hzero
    simp [Nat.div_eq_of_lt hh, Nat.mod_eq_of_lt hh] at hzero
    rw [hgQ,hpP]
    change c*(-3)^Q*2^((E+h)%m)+(C-c*(-3)^k)*(-3)^P*2^((a+h)%m)+3*C*2^h=0
    grind
  have hex := rotated_correction_exact p k g C c (2^((a+h)%m)) (2^h) (2^((E+h)%m))
    (by dsimp [p]; omega) hc3 (two_unit _) (two_unit _) hz
  have hPlo : a/m≤P := Nat.div_le_div_right (by omega)
  have hPhi : P≤a/m+1 := by
    have hh' := Nat.div_le_div_right (c:=m) (show a+h≤a+m*1 by omega)
    rw [Nat.add_mul_div_left _ _ hm] at hh'
    exact hh'
  exact ⟨p,by dsimp [p]; omega,hex⟩

/-- In the low sector, the correction is necessarily divisible by 3^(k+1).
    This follows even when its exact exponent need not be computed. -/
theorem correction_dvd_of_width_sum
    (m a E k H₁ H₂ H₃ : Nat) (c C : Int)
    (hm : 0<m) (ha : 2*m≤a) (hE : a+(k+1)*m≤E)
    (hc3 : c%3≠0)
    (hc : c.natAbs<2^H₁)
    (hd : (C-c*(-3)^k).natAbs<2^H₂)
    (hC : (3*C).natAbs<2^H₃)
    (hsize : width m E H₁+width m a H₂+width m 0 H₃<m)
    (hdiv : denominator m ∣ value [(c,E),(C-c*(-3)^k,a),(3*C,0)]) :
    (-3:Int)^(k+1)∣C := by
  obtain ⟨j,hj,t,ht,_⟩ := correction_of_width_sum m a E k H₁ H₂ H₃ c C hm ha hE hc3 hc hd hC hsize hdiv
  have ha2 : 2≤a/m := (Nat.le_div_iff_mul_le hm).mpr ha
  have hj1 : 1≤j := by omega
  refine ⟨(-3)^(j-1)*t,?_⟩
  rw [ht,show k+j=(k+1)+(j-1) by omega,Int.pow_add]
  grind

/-- Exact source-equation interface for any affine reverse node. This is
    independent of the parity or size of the accumulated affine history. -/
theorem source_low_large_correction
    (r a P b q w L x H₂ H₃ : Nat) (d : Int)
    (hr : 0<r)
    (hP : ((2:Int)^a+3)*(P:Int)+(3:Int)^(2*r)=((2:Int)^a)^(2*r))
    (hb : 2*(L:Int)*(b:Int)=(2:Int)^x*2^a*(P:Int)+d)
    (hp : b=(2^(w+1)+3)*q+3*2^w+w+3)
    (ha : 2*(w+1)≤a)
    (hmid : (d+(L:Int)*(5-2*((w+1:Nat):Int))-(2:Int)^x*3^(2*r)).natAbs<2^H₂)
    (hconst : (3*(d+(L:Int)*(5-2*((w+1:Nat):Int)))).natAbs<2^H₃)
    (hwidth : width (w+1) ((2*r+1)*a) (x+1)+width (w+1) a H₂+width (w+1) 0 H₃<w+1) :
    ∃ j : Nat, (j=a/(w+1)-1 ∨ j=a/(w+1)) ∧
      ∃ t : Int, d+(L:Int)*(5-2*((w+1:Nat):Int))=(-3)^(2*r+j)*t ∧ t%3≠0 := by
  let m:=w+1
  let c: Int := 2^x
  let C: Int := d+(L:Int)*(5-2*(m:Int))
  have hm : 0<m := by dsimp [m]; omega
  have ha' : 2*m≤a := ha
  have hE : a+(2*r+1)*m≤(2*r+1)*a := by
    have h1 := Nat.mul_le_mul_left (2*r) ha'
    have h2 := Nat.mul_le_mul_right m (show 2*r+1≤2*r*2 by omega)
    calc
      a+(2*r+1)*m ≤ a+(2*r*2)*m := Nat.add_le_add_left h2 _
      _ = a+(2*r)*(2*m) := by rw [Nat.mul_assoc]
      _ ≤ a+(2*r)*a := Nat.add_le_add_left h1 _
      _ = (2*r+1)*a := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have hN : (-3:Int)^(2*r)=(3:Int)^(2*r) := by rw [Int.pow_mul,Int.pow_mul]; rfl
  have hInt : (b:Int)=((2:Int)^m+3)*(q:Int)+3*(2:Int)^w+(w:Int)+3 := by
    dsimp [m]
    exact_mod_cast hp
  have hpowInt : (2:Int)^m=2*(2:Int)^w := by dsimp [m]; rw [Int.pow_succ,Int.mul_comm]
  have hdiv : denominator m∣2*(b:Int)+5-2*(m:Int) := by
    refine ⟨2*(q:Int)+3,?_⟩
    unfold denominator
    dsimp [m] at *
    grind
  have hdivL : denominator m∣(L:Int)*(2*(b:Int)+5-2*(m:Int)) := Int.dvd_mul_of_dvd_right hdiv
  have he : c*2^a*(P:Int)+C=(L:Int)*(2*(b:Int)+5-2*(m:Int)) := by dsimp [c,C]; grind
  rw [←he] at hdivL
  have hdivA : denominator m∣((2:Int)^a+3)*(c*2^a*(P:Int)+C) := Int.dvd_mul_of_dvd_right hdivL
  have hepow : (2:Int)^((2*r+1)*a)=((2:Int)^a)^(2*r)*(2:Int)^a := by
    rw [Nat.add_mul,Nat.one_mul,Int.pow_add,Nat.mul_comm (2*r),Int.pow_mul]
  have heA : ((2:Int)^a+3)*(c*2^a*(P:Int)+C)=value [(c,(2*r+1)*a),(C-c*(-3)^(2*r),a),(3*C,0)] := by
    simp only [value,Int.pow_zero,Int.mul_one,Int.add_zero,hepow,hN]
    grind
  rw [heA] at hdivA
  have hcle : c.natAbs<2^(x+1) := by
    change ((2:Int)^x).natAbs<2^(x+1)
    rw [Int.natAbs_pow,Nat.pow_succ]
    change 2^x<2^x*2
    have hpos := Nat.two_pow_pos x
    omega
  have hmid' : (C-c*(-3)^(2*r)).natAbs<2^H₂ := by simpa [C,c,hN,m] using hmid
  exact correction_of_width_sum m a ((2*r+1)*a) (2*r) (x+1) H₂ H₃ c C hm ha' hE
    (two_unit _) hcle hmid' hconst hwidth hdivA

/-- In any fixed affine history, a modulus larger than the valuation interval
    permits at most one exceptional denominator index, since 2L is a unit. -/
theorem unique_correction_candidate (k L m₁ m₂ : Nat) (d : Int)
    (hL : L.Coprime 3) (h₁ : m₁<3^k) (h₂ : m₂<3^k)
    (hC₁ : (-3:Int)^k ∣ d+(L:Int)*(5-2*(m₁:Int)))
    (hC₂ : (-3:Int)^k ∣ d+(L:Int)*(5-2*(m₂:Int))) : m₁=m₂ := by
  have hdiff := Int.dvd_sub hC₁ hC₂
  have he : d+(L:Int)*(5-2*(m₁:Int))-(d+(L:Int)*(5-2*(m₂:Int))) =
      ((m₂:Int)-(m₁:Int))*(2*(L:Int)) := by grind
  rw [he] at hdiff
  have hnat := Int.natAbs_dvd_natAbs.mpr hdiff
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hnat
  change 3^k ∣ ((m₂:Int)-(m₁:Int)).natAbs*(2*L) at hnat
  have hcop : (3^k).Coprime (2*L) :=
    Nat.Coprime.pow_left k (Nat.Coprime.mul_right (by decide : Nat.Coprime 3 2) hL.symm)
  have hD := hcop.dvd_of_dvd_mul_right hnat
  have hlt : ((m₂:Int)-(m₁:Int)).natAbs<3^k := by omega
  have hzero := Nat.eq_zero_of_dvd_of_lt hD hlt
  have heq := Int.natAbs_eq_zero.mp hzero
  omega

/-- A legal source-equation parent outside the width budget supplies the
    single-congruence filter, without needing binary resonance factoring. -/
theorem source_low_large_dvd
    (r a P b q w L x H₂ H₃ : Nat) (d : Int)
    (hr : 0<r)
    (hP : ((2:Int)^a+3)*(P:Int)+(3:Int)^(2*r)=((2:Int)^a)^(2*r))
    (hb : 2*(L:Int)*(b:Int)=(2:Int)^x*2^a*(P:Int)+d)
    (hp : b=(2^(w+1)+3)*q+3*2^w+w+3)
    (ha : 2*(w+1)≤a)
    (hmid : (d+(L:Int)*(5-2*((w+1:Nat):Int))-(2:Int)^x*3^(2*r)).natAbs<2^H₂)
    (hconst : (3*(d+(L:Int)*(5-2*((w+1:Nat):Int)))).natAbs<2^H₃)
    (hwidth : width (w+1) ((2*r+1)*a) (x+1)+width (w+1) a H₂+width (w+1) 0 H₃<w+1) :
    (-3:Int)^(2*r+1) ∣ d+(L:Int)*(5-2*((w+1:Nat):Int)) := by
  obtain ⟨j,hj,t,ht,_⟩ := source_low_large_correction r a P b q w L x H₂ H₃ d hr hP hb hp ha hmid hconst hwidth
  have hj1 : 1≤j := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0<w+1)).mpr ha
    omega
  refine ⟨(-3)^(j-1)*t,?_⟩
  rw [ht,show 2*r+j=(2*r+1)+(j-1) by omega,Int.pow_add]
  grind

#print axioms exact_three_power
#print axioms rotated_correction_exact
#print axioms correction_of_width_sum
#print axioms correction_dvd_of_width_sum
#print axioms source_low_large_correction
#print axioms unique_correction_candidate
#print axioms source_low_large_dvd
end BB6.Agent46.AffineThreeAdic
