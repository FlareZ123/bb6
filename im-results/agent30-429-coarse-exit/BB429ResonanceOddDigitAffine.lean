import BB429ResonanceOddDigitSource

namespace BB429.CoarseExit
set_option maxHeartbeats 10000000

private theorem pow4_linear_large (k : Nat) (hk : 10≤k) :
    (16384:Int)*(k:Int)≤(4:Int)^(k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h : 10≤k
      · have hh := ih h
        rw [show k+1-1=(k-1)+1 by omega,Int.pow_succ,Int.natCast_succ]
        omega
      · have he : k=9 := by omega
        subst k
        decide

private theorem pow16_linear_large (m : Nat) (hm : 2≤m) : (64:Int)*(m:Int)≤(16:Int)^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 2≤m
    · have hh := ih h
      rw [Int.pow_succ,Int.natCast_succ]
      omega
    · have he : m=1 := by omega
      subst m
      decide

/-- The true-phase evacuation band is guaranteed by broad affine envelopes.
    The deviation may grow with h; the only normalized condition is
    864 <= d/16^h <= 936. The actual minimal Cantor length is automatically
    much smaller than the outer scale. -/
theorem odd_digit_band_data_of_affine
    (m h I : Nat) (d a Y0 y : Int)
    (hm : 8192*(h+1)≤m)
    (hdlo : 864*(16:Int)^h≤d) (hdhi : d≤936*(16:Int)^h)
    (haL : 4*d*(m:Int)-(16:Int)^h*(m:Int)≤3*a)
    (haH : 3*a≤4*d*(m:Int)+(16:Int)^h*(m:Int))
    (hYlo : 72*(m:Int)≤Y0) (hYhi : Y0≤73*(m:Int))
    (hy : y=Y0+36*(m:Int)+27-18*(I:Int)) :
    OddDigitBandData m h I a y := by
  let T : Int := (16:Int)^h
  let B : Int := (a-18)/54
  have hT : 1≤T := by dsimp [T]; have hh := Int.pow_pos (m:=h) (show (0:Int)<16 by decide); omega
  have hm0 : 0≤(m:Int) := by omega
  have hTm := Int.mul_le_mul_of_nonneg_right hT hm0
  simp only [Int.one_mul] at hTm
  have hdL := Int.mul_le_mul_of_nonneg_right hdlo hm0
  have hdH := Int.mul_le_mul_of_nonneg_right hdhi hm0
  change (864*T)*(m:Int)≤d*(m:Int) at hdL
  change d*(m:Int)≤(936*T)*(m:Int) at hdH
  change 4*d*(m:Int)-T*(m:Int)≤3*a at haL
  change 3*a≤4*d*(m:Int)+T*(m:Int) at haH
  have hAlo : 3455*T*(m:Int)≤3*a := by grind +ring
  have hAhi : 3*a≤3745*T*(m:Int) := by grind +ring
  have hBdiv : 162*B≤3*a-54 ∧ 3*a-54<162*B+162 := by dsimp [B]; omega
  have hBLo : 21*T*(m:Int)≤B := by grind +ring
  have hBHi : 4*B≤93*T*(m:Int) := by grind +ring
  have hB4 : 16≤B := by grind +ring
  intro i hi hiI hlo hhi
  change (4:Int)^(i-1)≤B at hlo
  have hsmall : 128*i≤m := by
    by_cases hh : i≤2*h+10
    · omega
    · let k := i-2*h
      have hk : 10≤k := by dsimp [k]; omega
      have hki : 2*h+(k-1)=i-1 := by dsimp [k]; omega
      have hpow : (4:Int)^(i-1)=T*(4:Int)^(k-1) := by
        rw [←hki,Int.pow_add,Int.pow_mul]
        rfl
      rw [hpow] at hlo
      have hkpow := pow4_linear_large k hk
      have hkp := Int.mul_le_mul_of_nonneg_left hkpow (show 0≤T by omega)
      have hineq : T*(16384*(k:Int))≤T*(24*(m:Int)) := by grind +ring
      have hkm := Int.le_of_mul_le_mul_left hineq (show 0<T by omega)
      dsimp [k] at hkm
      push_cast at hkm
      have hcast : ((i-2*h:Nat):Int)=(i:Int)-2*(h:Int) := by rw [Int.natCast_sub (by omega)]; push_cast; rfl
      rw [hcast] at hkm
      omega
  let Y := y+18*((I-i:Nat):Int)
  let E := Y+42*(i:Int)
  have hY : Y=Y0+36*(m:Int)+27-18*(i:Int) := by dsimp [Y]; rw [Int.natCast_sub hiI,hy]; omega
  have hY2 : 431*(m:Int)≤4*(Y-27) := by omega
  have hE : E≤110*(m:Int) := by dsimp [E]; omega
  have hL : 74*B≤16*T*(Y-27) := by
    have hh := Int.mul_le_mul_of_nonneg_left hY2 (show 0≤4*T by omega)
    grind +ring
  have hH : 16*T*E≤84*B := by
    have hh := Int.mul_le_mul_of_nonneg_left hE (show 0≤16*T by omega)
    grind +ring
  have hiM : i<m+h+1 := by omega
  have hmargin : E+72*((m+h+1-i:Nat):Int)≤6*(16:Int)^m+27 := by
    have hp := pow16_linear_large m (by omega)
    omega
  have hpow : (16:Int)^(h+1)=16*T := by dsimp [T]; rw [Int.pow_succ]; omega
  rw [hpow]
  exact ⟨hB4,hiM,hL,hH,hmargin⟩

#print axioms odd_digit_band_data_of_affine
end BB429.CoarseExit
