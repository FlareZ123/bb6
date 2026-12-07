import LongRootArithmetic
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine

/-- Count High letters, each of which contributes one unit to both
weight and cost. Far contributes two weighted bits and six cost units. -/
def highCount : List Letter → Nat
  | [] => 0
  | .high::w => 1+highCount w
  | .far::w => highCount w

def farCount : List Letter → Nat
  | [] => 0
  | .high::w => farCount w
  | .far::w => 1+farCount w

private theorem cost_fold (w : List Letter) (c : Coeff) :
    (w.foldl advance c).cost=c.cost+(highCount w:Int)+6*(farCount w:Int) := by
  induction w generalizing c with
  | nil => simp [highCount,farCount]
  | cons l w ih =>
    rw [List.foldl_cons,ih]
    cases l <;> simp [advance,highCount,farCount] <;> omega

theorem word_counts (w : List Letter) :
    wordWeight w=highCount w+2*farCount w ∧
    (coeffs w).cost=(highCount w:Int)+6*(farCount w:Int) := by
  constructor
  · induction w with
    | nil => rfl
    | cons l w ih =>
      cases l <;> simp [wordWeight,highCount,farCount,bitWeight] at * <;> omega
  · unfold coeffs
    rw [cost_fold]
    simp [initial]

private theorem farCount_zero {w : List Letter} (hf : farCount w=0) :
    w=List.replicate (highCount w) .high := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l
    · simp [farCount] at hf
      simp only [highCount,show 1+highCount w=highCount w+1 by omega,List.replicate_succ]
      exact congrArg (List.cons .high) (ih hf)
    · simp [farCount] at hf

private theorem pow_mod_one {q : Int} (hq : q%7=1) (e : Nat) :
    q^e%7=1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ,Int.mul_emod,ih,hq]
    decide

theorem parametric_word_filters {v : List Letter} {k e : Nat}
    (hb : 2≤wordWeight v) (hb2 : wordWeight v%2=0)
    (hqdiv : (coeffs v).q∣42*(k:Int)+44+7*(coeffs v).offset)
    (hmod7 : ((coeffs v).q)^e%7=4 ∨ ((coeffs v).q)^e%7=2) :
    highCount v%6=4 ∧ 6≤wordWeight v := by
  have ⟨hweight,hcost⟩ := word_counts v
  obtain ⟨hpar,hq3,hf3⟩ := word_mod_invariant v
  have hS2 : (coeffs v).cost%2=0 := by omega
  have hq30 : (coeffs v).q%3=0 := by omega
  have hd3 : (3:Int)∣42*(k:Int)+44+7*(coeffs v).offset :=
    Int.dvd_trans (Int.dvd_iff_emod_eq_zero.mpr hq30) hqdiv
  have hz := Int.emod_eq_zero_of_dvd hd3
  have hH : highCount v%6=4 := by omega
  refine ⟨hH,?_⟩
  by_cases h : 6≤wordWeight v
  · exact h
  · exfalso
    have hh : highCount v=4 ∧ farCount v=0 := by omega
    have he := farCount_zero hh.2
    rw [hh.1] at he
    have hq : (coeffs v).q=15 := by rw [he]; decide
    rw [hq] at hmod7
    have hpow := pow_mod_one (q:=15) (by decide) e
    omega

private theorem pow_ge_linear {a : Int} (ha : 2≤a) {e : Nat} (he : 1≤e) :
    a*(e:Int)≤a^e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : e=0
    · subst e; simp [Int.pow_one]
    · have h1 := Int.mul_le_mul_of_nonneg_right (ih (by omega)) (by omega : 0≤a)
      have h2 := Int.mul_le_mul_of_nonneg_right ha (show 0≤a*(e:Int) from Int.mul_nonneg (by omega) (by omega))
      have h3 := Int.mul_le_mul_of_nonneg_left (show (e:Int)+1≤2*(e:Int) by omega) (by omega : 0≤a)
      rw [Int.pow_succ,Int.natCast_succ]
      rw [show 2*(a*(e:Int))=a*(2*(e:Int)) by ac_rfl] at h2
      rw [show (a*(e:Int))*a=a*(a*(e:Int)) by ac_rfl] at h1
      omega

private theorem positive_numerator {a f b e K d : Int} {t : Nat}
    (ha : 2≤a) (hb : 0≤b ∧ b≤a) (hf : f≤a)
    (ht : 1≤t) (he : e=(t:Int))
    (hK : 128≤K) (hd : d≤36) :
    0<K*a^t-7*b*e-d-28*f := by
  have hp := pow_ge_linear ha ht
  have ht' : 1≤e := by omega
  have hpa : a≤a^t := by
    have h := Int.mul_le_mul_of_nonneg_left ht' (by omega : 0≤a)
    rw [Int.mul_one,he] at h
    omega
  have hb' := Int.mul_le_mul_of_nonneg_right hb.2 (by omega : 0≤e)
  have hk' := Int.mul_le_mul_of_nonneg_right hK (by omega : 0≤a^t)
  rw [←he] at hp
  have hb7 := Int.mul_le_mul_of_nonneg_left hb' (by decide : (0:Int)≤7)
  rw [←Int.mul_assoc] at hb7
  omega

/-- One exact arithmetic parameter determines the entire Far run. This
is a necessary equality, not just a congruence or a bound. -/
theorem parametric_five {k r b e : Nat} {a f : Int}
    (ha : 2≤a) (hb : (b:Int)≤a) (hf : f≤a) (hr : 0<r) (he : 1≤e)
    (hm : (b+2*r)*e=24*k+20)
    (hT : 2*(16+35*a)*a^e+42*(r:Int)*a=42*(k:Int)+44+7*f) :
    12*a<(e:Int) ∧
    14*(r:Int)*((e:Int)-12*a)=8*(16+35*a)*a^e-7*(b:Int)*(e:Int)-36-28*f ∧
    a^e<88*((k:Int)+1) ∧ a^e%7=4 := by
  have hm' : ((b:Int)+2*(r:Int))*(e:Int)=24*(k:Int)+20 := by exact_mod_cast hm
  have heq : 14*(r:Int)*((e:Int)-12*a)=
      8*(16+35*a)*a^e-7*(b:Int)*(e:Int)-36-28*f := by
    grind
  have hpos := positive_numerator (a:=a) (f:=f) (b:=b) (e:=e) (K:=8*(16+35*a)) (d:=36)
    ha ⟨by omega,hb⟩ hf he rfl (by omega) (by omega)
  have hE : 12*a<(e:Int) := by
    by_cases hn : (e:Int)≤12*a
    · have hh := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤14*(r:Int) by omega)
        (show (e:Int)-12*a≤0 by omega)
      omega
    · omega
  have hpow : 0<a^e := Int.pow_pos (by omega)
  have hc := Int.mul_le_mul_of_nonneg_right (show 1≤2*(16+35*a) by omega) (by omega : 0≤a^e)
  have hj : 0≤42*(r:Int)*a := Int.mul_nonneg (by omega) (by omega)
  have hra : a≤(r:Int)*a := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤(r:Int) by omega) (by omega : 0≤a)
    simpa using h
  have hJ : 42*(r:Int)*a=42*((r:Int)*a) := by ac_rfl
  have h7a : 7*a<42*(k:Int)+44 := by omega
  have hbound : a^e<88*((k:Int)+1) := by omega
  have hmod := congrArg (fun z : Int => z%7) hT
  rw [Int.add_emod (2*(16+35*a)*a^e),Int.mul_emod (2*(16+35*a))] at hmod
  have hm1 : (2*(16+35*a))%7=4 := by omega
  have hm2 : (42*(r:Int)*a)%7=0 := by
    have h := Int.mul_emod (42*(r:Int)) a 7
    rw [show (42*(r:Int))%7=0 by omega] at h
    simpa using h
  rw [hm1,hm2] at hmod
  omega

theorem parametric_eight {k r b e : Nat} {a f : Int}
    (ha : 2≤a) (hb : (b:Int)≤a) (hf : f≤a) (hr : 0<r) (he : 1≤e)
    (hm : (b+2*r)*e=24*k+22)
    (hT : 4*(2+7*a)*a^e+42*(r:Int)*a=42*(k:Int)+44+7*f) :
    12*a<(e:Int) ∧
    14*(r:Int)*((e:Int)-12*a)=16*(2+7*a)*a^e-7*(b:Int)*(e:Int)-22-28*f ∧
    a^e<88*((k:Int)+1) ∧ a^e%7=2 := by
  have hm' : ((b:Int)+2*(r:Int))*(e:Int)=24*(k:Int)+22 := by exact_mod_cast hm
  have heq : 14*(r:Int)*((e:Int)-12*a)=
      16*(2+7*a)*a^e-7*(b:Int)*(e:Int)-22-28*f := by
    grind
  have hpos := positive_numerator (a:=a) (f:=f) (b:=b) (e:=e) (K:=16*(2+7*a)) (d:=22)
    ha ⟨by omega,hb⟩ hf he rfl (by omega) (by omega)
  have hE : 12*a<(e:Int) := by
    by_cases hn : (e:Int)≤12*a
    · have hh := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤14*(r:Int) by omega)
        (show (e:Int)-12*a≤0 by omega)
      omega
    · omega
  have hpow : 0<a^e := Int.pow_pos (by omega)
  have hc := Int.mul_le_mul_of_nonneg_right (show 1≤4*(2+7*a) by omega) (by omega : 0≤a^e)
  have hj : 0≤42*(r:Int)*a := Int.mul_nonneg (by omega) (by omega)
  have hra : a≤(r:Int)*a := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤(r:Int) by omega) (by omega : 0≤a)
    simpa using h
  have hJ : 42*(r:Int)*a=42*((r:Int)*a) := by ac_rfl
  have h7a : 7*a<42*(k:Int)+44 := by omega
  have hbound : a^e<88*((k:Int)+1) := by omega
  have hmod := congrArg (fun z : Int => z%7) hT
  rw [Int.add_emod (4*(2+7*a)*a^e),Int.mul_emod (4*(2+7*a))] at hmod
  have hm1 : (4*(2+7*a))%7=1 := by omega
  have hm2 : (42*(r:Int)*a)%7=0 := by
    have h := Int.mul_emod (42*(r:Int)) a 7
    rw [show (42*(r:Int))%7=0 by omega] at h
    simpa using h
  rw [hm1,hm2] at hmod
  omega

#print axioms word_counts
#print axioms parametric_word_filters
#print axioms parametric_five
#print axioms parametric_eight
end BB6.Agent2F321LongTail
