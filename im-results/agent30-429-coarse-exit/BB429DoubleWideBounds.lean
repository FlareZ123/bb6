import BB429DoubleBounds

namespace BB429.DoubleResonance
set_option maxHeartbeats 12000000

/-- Endpoint bounds without the restriction c≤m. The same polynomial
    envelope works with the enlarged scale L=m+c. -/
theorem double_error_wide (C B : List Bool) (m c z delta : Int)
    (hm : 1≤m) (hc : c=1+12*value C)
    (hI : 2*(B.length:Int)≤4*m+3)
    (hscale : 27*value B=12*c*m+9*c*c-2*(count 0 C+firstSum 0 C))
    (hz : z=3*(36*m+18*c+23-4*count 0 C)+12*count 0 B)
    (hdelta : delta=(3*value B+1)*(36*m+18*c+23-4*count 0 C)+4*count 0 B-3-secondSum 0 B) :
    6≤delta ∧ delta≤512*c*(m+c)*(m+c) ∧ 0≤z ∧ z≤315*(m+c) := by
  let N := count 0 C
  let Q := N+firstSum 0 C
  let b := value B
  let M := count 0 B
  let P := secondSum 0 B
  let G := 36*m+18*c+23-4*N
  let L := m+c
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
  have hL1 : 1≤L := by dsimp [L]; omega
  have hN0 : 0≤N := hN.1
  have hNsmall : 2*N≤c := by have h := hN.2.2; omega
  have hG : 36*m+16*c+23≤G ∧ G≤59*L := by dsimp [G,L]; constructor <;> omega
  have hQ0 : 0≤Q := by dsimp [Q]; omega
  have hcc : 0≤c*c := Int.mul_nonneg (by omega) (by omega)
  have hcm : 0≤c*m := Int.mul_nonneg (by omega) (by omega)
  have hCL : c*L=c*m+c*c := by dsimp [L]; grind +ring
  have hB : b≤c*L := by grind +ring
  have hM' : M≤7*L := by dsimp [L]; omega
  have hP' : P≤(36*m+72)*b := Int.le_trans hP.2 (Int.mul_le_mul_of_nonneg_right (by omega) hb)
  have hprodlo : (3*b+1)*(36*m+16*c+23)≤(3*b+1)*G := Int.mul_le_mul_of_nonneg_left hG.1 (by omega)
  have hprodhi : (3*b+1)*G≤(3*b+1)*(59*L) := Int.mul_le_mul_of_nonneg_left hG.2 (by omega)
  have hMb : M*b≤7*L*b := Int.mul_le_mul_of_nonneg_right hM' hb
  have hbmul : b*L≤c*L*L := Int.mul_le_mul_of_nonneg_right hB (by omega)
  have hCL0 : L≤c*L := by have h := Int.mul_le_mul_of_nonneg_right hc1 (by omega : 0≤L); simpa using h
  have hLL : c*L≤c*L*L := by
    have h := Int.mul_le_mul_of_nonneg_left hL1 (Int.mul_nonneg (by omega : 0≤c) (by omega : 0≤L))
    simpa using h
  have hprodlo' : (3*b+1)*(36*m+16*c+23)-(36*m+72)*b=b*(72*m+48*c-3)+36*m+16*c+23 := by grind +ring
  have hnneg : 0≤b*(72*m+48*c-3) := Int.mul_nonneg hb (by omega)
  have hprodhi' : (3*b+1)*(59*L)=177*(b*L)+59*L := by grind +ring
  have hMb' : 7*L*b=7*(b*L) := by grind +ring
  have hMb2 : M*b≤7*(b*L) := by rw [←hMb']; exact hMb
  have hPlo : -12*(M*b)≤P := by have h := hP.1; grind +ring
  have hM0 := hM.1
  constructor
  · omega
  · constructor
    · change delta≤512*c*L*L
      rw [show 512*c*L*L=512*(c*L*L) by grind +ring]
      omega
    · change 0≤z ∧ z≤315*L
      constructor <;> omega

#print axioms double_error_wide
end BB429.DoubleResonance

namespace BB429.DoubleResonance
set_option maxRecDepth 10000

private theorem linear16wide (h : Nat) (hh : 2≤h) : 16*(h:Int)+15≤16^h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hd : 2≤h
    · have h0 := ih hd
      rw [Int.pow_succ,Int.natCast_succ]
      omega
    · have he : h=1 := by omega
      subst h
      decide

/-- Exponential scale dominates both unrestricted endpoint bounds when the
    first coefficient is at most 16^(m/16). -/
theorem wide_scale_bound (m : Nat) (c : Int)
    (hm : 64≤m) (hc : 1≤c) (hcP : c≤(16:Int)^(m/16)) :
    512*c*((m:Int)+c)*((m:Int)+c)≤(16:Int)^(m/4) ∧
      315*((m:Int)+c)≤(16:Int)^(m/4) := by
  let h := m/16
  let P : Int := 16^h
  have hh : 4≤h := by dsimp [h]; omega
  have hP : 0<P := Int.pow_pos (by decide)
  have hPbig : 2048≤P := by
    have hmono := Nat.pow_le_pow_right (by decide : 0<16) hh
    have hi : ((16^4:Nat):Int)≤((16^h:Nat):Int) := Int.ofNat_le.mpr hmono
    rw [Int.natCast_pow,Int.natCast_pow] at hi
    exact Int.le_trans (by decide : (2048:Int)≤16^4) hi
  have hmP : (m:Int)≤P := by
    have hlin := linear16wide h (by omega)
    dsimp [h,P] at *
    omega
  change c≤P at hcP
  have hL : 0≤(m:Int)+c := by omega
  have hLP : (m:Int)+c≤2*P := by omega
  have hL2 := Int.mul_le_mul hLP hLP hL (by omega)
  have hprod := Int.mul_le_mul hcP hL2 (Int.mul_nonneg hL hL) (by omega : 0≤P)
  have hcube : 512*c*((m:Int)+c)*((m:Int)+c)≤2048*P^3 := by grind +ring
  have hP3 : 0≤P^3 := Int.pow_nonneg (by omega)
  have hP4 := Int.mul_le_mul_of_nonneg_right hPbig hP3
  have hP4' : P^4=(16:Int)^(4*h) := by dsimp [P]; rw [Nat.mul_comm 4 h, Int.pow_mul]
  have hpow : (16:Int)^(4*h)≤16^(m/4) := by
    have hn : 4*h≤m/4 := by dsimp [h]; omega
    have hmono := Nat.pow_le_pow_right (by decide : 0<16) hn
    exact_mod_cast hmono
  have hP4lo : 630*P≤P^4 := by
    have hP2 : P≤P*P := by
      have h := Int.mul_le_mul_of_nonneg_left (show 1≤P by omega) (show 0≤P by omega)
      simpa using h
    have hP3' : P*P≤P*P*P := by
      have h := Int.mul_le_mul_of_nonneg_left (show 1≤P by omega) (Int.mul_nonneg (by omega : 0≤P) (by omega : 0≤P))
      simpa using h
    have h := Int.mul_le_mul_of_nonneg_right (show 630≤P by omega) (show 0≤P by omega)
    have h' := Int.mul_le_mul_of_nonneg_right hP3' (show 0≤P by omega)
    grind +ring
  rw [←hP4'] at hpow
  constructor <;> grind +ring

/-- The separation regime m≥16k+32 implies the wide coefficient budget,
    uniformly in the first word and with no assumption c≤m. -/
theorem wide_coefficient_bound (C : List Bool) (k m : Nat)
    (hm : 16*k+32≤m)
    (hC : 3*value C≤4*(4:Int)^k) :
    1+12*value C≤(16:Int)^(m/16) := by
  have hA : 0<(4:Int)^k := Int.pow_pos (by decide)
  have hbase_all : ∀ a : Nat, (4:Int)^a≤16^a := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      rw [Int.pow_succ,Int.pow_succ]
      have h := Int.pow_nonneg (m:=a) (by decide : (0:Int)≤16)
      omega
  have hbase := hbase_all k
  have hn : k+2≤m/16 := by omega
  have hmono := Nat.pow_le_pow_right (by decide : 0<16) hn
  have hpow : (16:Int)^(k+2)≤16^(m/16) := by exact_mod_cast hmono
  rw [Int.pow_add] at hpow
  change (16:Int)^k*256≤16^(m/16) at hpow
  omega

#print axioms wide_scale_bound
#print axioms wide_coefficient_bound
end BB429.DoubleResonance
