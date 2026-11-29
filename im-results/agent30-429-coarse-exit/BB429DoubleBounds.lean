import BB429TripleFilter

namespace BB429.DoubleResonance
set_option maxHeartbeats 12000000

theorem count_bounds (r : Nat) (ds : List Bool) :
    0≤count r ds ∧ count r ds≤2*(ds.length:Int) ∧ count r ds≤2*value ds := by
  induction ds generalizing r with
  | nil => simp [count,value]
  | cons b bs ih =>
    obtain ⟨h1,h2,h3⟩ := ih (r+1)
    have hv := value_range bs
    cases b <;> simp [count,value,weight] <;> (try split) <;> omega

theorem firstSum_nonneg (r : Nat) (ds : List Bool) : 0≤firstSum r ds := by
  induction ds generalizing r with
  | nil => simp [firstSum]
  | cons b bs ih =>
    have h := ih (r+1)
    have hc := (count_bounds (r+1) bs).1
    cases b <;> simp [firstSum,firstCost] <;> (try split) <;> omega

theorem lowSum_nonneg (r : Nat) (n : Int) (ds : List Bool) (hn : 0≤n) :
    0≤lowSum r n ds := by
  induction ds generalizing r n with
  | nil => simp [lowSum]
  | cons b bs ih =>
    have hw : 0≤weight r := by unfold weight; split <;> decide
    cases b
    · simp [lowSum]; have h := ih (r+1) n hn; omega
    · have hh := ih (r+1) (n+weight r) (by omega)
      simp [lowSum,secondCost]
      split <;> omega

theorem secondSum_bounds (r : Nat) (ds : List Bool) :
    -12*count r ds*value ds≤secondSum r ds ∧
    secondSum r ds≤(18*((r+ds.length : Nat):Int)+45)*value ds := by
  constructor
  · have h := lowSum_nonneg r 0 ds (by decide)
    rw [lowSum_eq] at h
    grind +ring
  · induction ds generalizing r with
    | nil => simp [secondSum,value]
    | cons b bs ih =>
      have h := ih (r+1)
      have hv := (value_range bs).1
      have hc := (count_bounds (r+1) bs).1
      simp [secondSum,value,secondCost]
      push_cast at h ⊢
      cases b <;> simp <;> (try split) <;> grind +ring

/-- Explicit polynomial envelope for the second-resonance errors.
    The hypothesis on word length comes directly from K+2I=4m+3. -/
theorem double_error_bounds (C B : List Bool) (m c z delta : Int)
    (hm : 1≤m) (hc : c=1+12*value C) (hcm : c≤m)
    (hI : 2*(B.length:Int)≤4*m+3)
    (hscale : 27*value B=12*c*m+9*c*c-2*(count 0 C+firstSum 0 C))
    (hz : z=3*(36*m+18*c+23-4*count 0 C)+12*count 0 B)
    (hdelta : delta=(3*value B+1)*(36*m+18*c+23-4*count 0 C)+4*count 0 B-3-secondSum 0 B) :
    6≤delta ∧ delta≤512*c*m*m ∧ 0≤z ∧ z≤315*m := by
  let N := count 0 C
  let Q := N+firstSum 0 C
  let b := value B
  let M := count 0 B
  let P := secondSum 0 B
  let G := 36*m+18*c+23-4*N
  have hC := value_range C
  have hb := (value_range B).1
  have hN := count_bounds 0 C
  have hM := count_bounds 0 B
  have hQ := firstSum_nonneg 0 C
  have hP := secondSum_bounds 0 B
  change 0≤b at hb
  change 0≤N ∧ N≤2*(C.length:Int) ∧ N≤2*value C at hN
  change 0≤M ∧ M≤2*(B.length:Int) ∧ M≤2*b at hM
  simp only [Nat.zero_add] at hP
  change -12*M*b≤P ∧ P≤(18*(B.length:Int)+45)*b at hP
  change 27*b=12*c*m+9*c*c-2*Q at hscale
  change z=3*G+12*M at hz
  change delta=(3*b+1)*G+4*M-3-P at hdelta
  have hc1 : 1≤c := by omega
  have hN0 : 0≤N := hN.1
  have hNsmall : 2*N≤c := by have h := hN.2.2; omega
  have hG : 36*m+16*c+23≤G ∧ G≤77*m := by dsimp [G]; constructor <;> omega
  have hQ0 : 0≤Q := by dsimp [Q]; omega
  have hcc : c*c≤c*m := Int.mul_le_mul_of_nonneg_left hcm (by omega)
  have hscale' : 27*b=12*(c*m)+9*(c*c)-2*Q := by rw [hscale]; grind +ring
  have hB : b≤c*m := by omega
  have hM' : M≤7*m := by omega
  have hP' : P≤(36*m+72)*b := Int.le_trans hP.2 (Int.mul_le_mul_of_nonneg_right (by omega) hb)
  have hprodlo : (3*b+1)*(36*m+16*c+23)≤(3*b+1)*G := Int.mul_le_mul_of_nonneg_left hG.1 (by omega)
  have hprodhi : (3*b+1)*G≤(3*b+1)*(77*m) := Int.mul_le_mul_of_nonneg_left hG.2 (by omega)
  have hMb : M*b≤7*m*b := Int.mul_le_mul_of_nonneg_right hM' hb
  have hbmul : b*m≤c*m*m := Int.mul_le_mul_of_nonneg_right hB (by omega)
  have hcm0 : m≤c*m := by have h := Int.mul_le_mul_of_nonneg_right hc1 (by omega : 0≤m); simpa using h
  have hmm : c*m≤c*m*m := by have h := Int.mul_le_mul_of_nonneg_left hm (by omega : 0≤c*m); simpa using h
  have hprodlo' : (3*b+1)*(36*m+16*c+23)-(36*m+72)*b=b*(72*m+48*c-3)+36*m+16*c+23 := by grind +ring
  have hnneg : 0≤b*(72*m+48*c-3) := Int.mul_nonneg hb (by omega)
  have hprodhi' : (3*b+1)*(77*m)=231*(b*m)+77*m := by grind +ring
  have hMb' : 7*m*b=7*(b*m) := by grind +ring
  have hMb2 : M*b≤7*(b*m) := by rw [←hMb']; exact hMb
  have hPlo : -12*(M*b)≤P := by have h := hP.1; grind +ring
  have hM0 := hM.1
  constructor
  · omega
  · constructor
    · rw [show 512*c*m*m=512*(c*m*m) by grind +ring]
      omega
    · constructor <;> omega

private theorem cube_mono (a b : Int) (ha : 0≤a) (hab : a≤b) : a*a*a≤b*b*b := by
  have h1 := Int.mul_le_mul hab hab ha (by omega)
  exact Int.mul_le_mul h1 hab ha (Int.mul_nonneg (by omega) (by omega))

theorem cubic_scale_bound (s t : Nat) (hs : 6≤s) (ht : t<4) :
    512*((4*s+t:Nat):Int)^3≤16^s := by
  have h : 512*(4*(s:Int)+3)^3≤16^s := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases h : 6≤s
      · have hh := ih h
        have hmono := cube_mono (4*(s:Int)+7) (2*(4*(s:Int)+3)) (by omega) (by omega)
        rw [show (16:Int)^(s+1)=16^s*16 by exact Int.pow_succ ..,Int.natCast_succ]
        have he : (4*(s:Int)+7)^3≤8*(4*(s:Int)+3)^3 := by grind +ring
        have he' : (4*((s:Int)+1)+3)^3=(4*(s:Int)+7)^3 := by grind +ring
        calc
          512*(4*((s:Int)+1)+3)^3 = 512*(4*(s:Int)+7)^3 := by rw [he']
          _ ≤ 512*(8*(4*(s:Int)+3)^3) := Int.mul_le_mul_of_nonneg_left he (by decide)
          _ ≤ (16:Int)^s*16 := by
            have hnon : 0≤(4*(s:Int)+3)^3 := Int.pow_nonneg (by omega)
            omega
      · have he : s=5 := by omega
        subst s
        decide
  have hmono := cube_mono ((4*s+t:Nat):Int) (4*(s:Int)+3) (by omega) (by push_cast; omega)
  grind +ring

#print axioms double_error_bounds
#print axioms cubic_scale_bound
end BB429.DoubleResonance
