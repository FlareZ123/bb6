import Std
namespace BB6.Agent46WindowScreen

/-- A local product window can be recovered exactly from a short slice of
    the multiplicand if the lower/upper carry endpoints agree. The bases
    a, b and c correspond to 2^cut, 2^guardedShift and 2^width. -/
theorem guarded_product_window (p f a b c : Nat)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (guard : (((p/a)%(b*c))*f+f-1)/b = (((p/a)%(b*c))*f)/b) :
    (p*f/(a*b))%c = ((((p/a)%(b*c))*f)/b)%c := by
  let P := p/a
  let R := p%a
  let U := P/(b*c)
  let H := P%(b*c)
  let J := R*f/a
  have hp : a*P+R=p := Nat.div_add_mod p a
  have hP : (b*c)*U+H=P := Nat.div_add_mod P (b*c)
  have hJ : J<f := by
    apply (Nat.div_lt_iff_lt_mul ha).2
    rw [Nat.mul_comm f a]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt p ha) hf
  have h1 : p*f/a=P*f+J := by
    rw [←hp,Nat.add_mul,Nat.mul_assoc,Nat.mul_add_div ha]
  have h2 : (P*f+J)/b = c*U*f+(H*f+J)/b := by
    rw [←hP,Nat.add_mul,Nat.add_assoc]
    rw [show (b*c)*U*f=b*(c*U*f) by ac_rfl,Nat.mul_add_div hb]
  have hl : (H*f)/b ≤ (H*f+J)/b := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hj1 : J+1≤f := hJ
  have hj2 : H*f+J+1≤H*f+f := by simpa [Nat.add_assoc] using Nat.add_le_add_left hj1 (H*f)
  have hu : (H*f+J)/b ≤ (H*f+f-1)/b := Nat.div_le_div_right (by omega)
  change (H*f+f-1)/b=(H*f)/b at guard
  have eq : (H*f+J)/b=H*f/b := by omega
  rw [←Nat.div_div_eq_div_mul,h1,h2,eq]
  change (c*U*f+H*f/b)%c=(H*f/b)%c
  rw [Nat.mul_assoc c U f,Nat.add_comm,Nat.add_mul_mod_self_left]

/-- The weighted digit sum and its approximate quotient bound the exact
    quotient correction by 3W, for either sign of the sum or weights. -/
theorem quotient_correction (B W S Q k : Int)
    (hB : 0<B) (hW : 0<W) (he : S=(B+3)*k)
    (hlo : -(W*B)≤S-B*Q) (hhi : S-B*Q≤W*B)
    (hloS : -(W*B)*B≤2*S) (hhiS : 2*S≤(W*B)*B) :
    -(3*W)<k-Q ∧ k-Q<3*W := by
  have hWB : 0<W*B := Int.mul_pos hW hB
  have hh : 2*S=(B+3)*(2*k) := by rw [he]; ac_rfl
  have hkb : 2*k<W*B := by
    by_cases h : 2*k<W*B
    · exact h
    · have h' : W*B≤2*k := by omega
      have H := Int.mul_le_mul_of_nonneg_left h' (show 0≤B+3 by omega)
      rw [←hh,Int.add_mul,Int.mul_comm B (W*B)] at H
      omega
  have hka : -(W*B)<2*k := by
    by_cases h : -(W*B)<2*k
    · exact h
    · have h' : 2*k≤ -(W*B) := by omega
      have H := Int.mul_le_mul_of_nonneg_left h' (show 0≤B+3 by omega)
      rw [←hh,Int.add_mul,Int.mul_neg,Int.mul_neg,Int.mul_comm B (W*B)] at H
      rw [Int.neg_mul] at hloS
      omega
  have ht : B*(k-Q) = (S-B*Q)-3*k := by
    rw [he,Int.add_mul,Int.mul_sub]
    omega
  constructor
  · apply (Int.mul_lt_mul_left hB).1
    rw [ht,Int.mul_neg,←Int.mul_assoc,Int.mul_comm B 3,Int.mul_assoc,Int.mul_comm B W]
    omega
  · apply (Int.mul_lt_mul_left hB).1
    rw [ht,←Int.mul_assoc,Int.mul_comm B 3,Int.mul_assoc,Int.mul_comm B W]
    omega

/-- The residue of the candidate quotient correction must be near one of
    the two ends of the modulus interval. -/
theorem residue_necessary (B W S Q k M I : Int)
    (hB : 0<B) (hW : 0<W) (he : S=(B+3)*k)
    (hlo : -(W*B)≤S-B*Q) (hhi : S-B*Q≤W*B)
    (hloS : -(W*B)*B≤2*S) (hhiS : 2*S≤(W*B)*B)
    (hM : 3*W<M) (hdiv : M ∣ B) (hinv : ∃ t : Int, 3*I=1+M*t) :
    (I*S-Q)%M≤3*W ∨ M-(I*S-Q)%M≤3*W := by
  obtain ⟨hl,hu⟩ := quotient_correction B W S Q k hB hW he hlo hhi hloS hhiS
  obtain ⟨b,hb⟩ := hdiv
  obtain ⟨t,ht⟩ := hinv
  have hI : I*S-Q=(k-Q)+M*(I*b*k+t*k) := by
    rw [he,Int.add_mul,Int.mul_add,←Int.mul_assoc I B k,←Int.mul_assoc I 3 k,Int.mul_comm I 3,ht,hb,Int.mul_comm M b,←Int.mul_assoc I b M,Int.mul_comm (I*b) M,Int.mul_assoc M,Int.add_mul,Int.one_mul,Int.mul_assoc M,Int.mul_add]
    omega
  rw [hI,Int.add_mul_emod_self_left]
  by_cases h : 0≤k-Q
  · left
    rw [Int.emod_eq_of_lt h (by omega)]
    omega
  · right
    have H : (k-Q+M)%M=k-Q+M := Int.emod_eq_of_lt (by omega) (by omega)
    have H' : (k-Q+M)%M=(k-Q)%M := by
      simpa using Int.add_mul_emod_self_left (k-Q) M 1
    rw [←H',H]
    omega

/-- Each pair is a signed digit weight and a nonnegative shifted digit.
    The approximate quotient uses the digit before multiplication by the weight. -/
def sumS : List (Int × Nat) → Int
  | [] => 0
  | (w,x)::xs => w*(x:Int)+sumS xs

def sumQ (B : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (w,x)::xs => w*((x/B:Nat):Int)+sumQ B xs

def sumW : List (Int × Nat) → Int
  | [] => 0
  | (w,_)::xs => (w.natAbs:Int)+sumW xs

theorem signed_bounds (w : Int) (x y : Nat) (hx : x≤y) :
    -(w.natAbs:Int)*(y:Int)≤w*(x:Int) ∧ w*(x:Int)≤(w.natAbs:Int)*(y:Int) := by
  have hw1 : w≤(w.natAbs:Int) := Int.le_natAbs
  have hw2 : -(w.natAbs:Int)≤w := by
    have H : -w≤((-w).natAbs:Int) := Int.le_natAbs
    rw [Int.natAbs_neg] at H
    omega
  have hxy : (x:Int)≤(y:Int) := Int.ofNat_le.mpr hx
  have hp : 0≤(w.natAbs:Int) := Int.ofNat_nonneg _
  have h1 := Int.mul_le_mul_of_nonneg_right hw1 (Int.ofNat_nonneg x)
  have h2 := Int.mul_le_mul_of_nonneg_right hw2 (Int.ofNat_nonneg x)
  have h3 := Int.mul_le_mul_of_nonneg_left hxy hp
  rw [Int.neg_mul] at h2
  rw [Int.neg_mul]
  omega

theorem digit_bounds (B x : Nat) (w : Int) (hB : 0<B) (hx : 2*x≤B*B) :
    -((w.natAbs:Int)*(B:Int))≤w*(x:Int)-(B:Int)*(w*((x/B:Nat):Int)) ∧
    w*(x:Int)-(B:Int)*(w*((x/B:Nat):Int))≤(w.natAbs:Int)*(B:Int) ∧
    -((w.natAbs:Int)*(B:Int))*(B:Int)≤2*(w*(x:Int)) ∧
    2*(w*(x:Int))≤(w.natAbs:Int)*(B:Int)*(B:Int) := by
  have h := Nat.div_add_mod x B
  have hi := congrArg (fun t : Nat => (t:Int)) h
  simp only [Int.natCast_add,Int.natCast_mul] at hi
  have he : w*(x:Int)-(B:Int)*(w*((x/B:Nat):Int))=w*((x%B:Nat):Int) := by
    have h' := congrArg (fun t : Int => w*t) hi
    rw [Int.mul_add,←Int.mul_assoc,Int.mul_comm w (B:Int),Int.mul_assoc] at h'
    omega
  obtain ⟨hl,hu⟩ := signed_bounds w (x%B) B (Nat.le_of_lt (Nat.mod_lt x hB))
  obtain ⟨hL,hU⟩ := signed_bounds w (2*x) (B*B) hx
  simp only [Int.natCast_mul] at hL hU
  change -(w.natAbs:Int)*((B:Int)*(B:Int)) ≤ w*(2*(x:Int)) at hL
  change w*(2*(x:Int)) ≤ (w.natAbs:Int)*((B:Int)*(B:Int)) at hU
  rw [←Int.mul_assoc w 2,Int.mul_comm w 2,Int.mul_assoc] at hL hU
  rw [Int.neg_mul] at hl hL
  rw [←Int.mul_assoc,←Int.mul_assoc] at hL
  rw [←Int.mul_assoc] at hU
  exact ⟨by rw [he]; exact hl,by rw [he]; exact hu,by simpa only [Int.neg_mul, Int.mul_assoc] using hL,by simpa only [Int.mul_assoc] using hU⟩

theorem weighted_bounds (B : Nat) (xs : List (Int × Nat)) (hB : 0<B)
    (hs : ∀ t ∈ xs, 2*t.2 ≤ B*B) :
    -(sumW xs*(B:Int)) ≤ sumS xs-(B:Int)*sumQ B xs ∧
    sumS xs-(B:Int)*sumQ B xs ≤ sumW xs*(B:Int) ∧
    -(sumW xs*(B:Int))*(B:Int) ≤ 2*sumS xs ∧
    2*sumS xs ≤ sumW xs*(B:Int)*(B:Int) := by
  induction xs with
  | nil => simp [sumS,sumQ,sumW]
  | cons t xs ih =>
    obtain ⟨w,x⟩ := t
    obtain ⟨h1,h2,h3,h4⟩ := digit_bounds B x w hB (hs (w,x) (by simp))
    obtain ⟨H1,H2,H3,H4⟩ := ih (fun t ht => hs t (by simp [ht]))
    simp only [sumW,sumS,sumQ,Int.add_mul,Int.mul_add,Int.neg_add,Int.neg_mul] at *
    omega

theorem shifted_digit_small (B d scale : Nat) (hd : d<B) (hs : 2*scale≤B) :
    2*(d*scale)≤B*B := by
  rw [show 2*(d*scale)=d*(2*scale) by ac_rfl]
  exact Nat.mul_le_mul (Nat.le_of_lt hd) hs

theorem weighted_screen_sound (B : Nat) (xs : List (Int × Nat)) (M I : Int)
    (hB : 0<B) (hW : 0<sumW xs) (hs : ∀ t∈xs, 2*t.2≤B*B)
    (hM : 3*sumW xs<M) (hdiv : M ∣ (B:Int))
    (hinv : ∃ t : Int, 3*I=1+M*t) (hlegal : (B:Int)+3 ∣ sumS xs) :
    (I*sumS xs-sumQ B xs)%M≤3*sumW xs ∨ M-(I*sumS xs-sumQ B xs)%M≤3*sumW xs := by
  obtain ⟨k,hk⟩ := hlegal
  obtain ⟨h1,h2,h3,h4⟩ := weighted_bounds B xs hB hs
  exact residue_necessary B (sumW xs) (sumS xs) (sumQ B xs) k M I (by omega) hW hk h1 h2 h3 h4 hM hdiv hinv

#print axioms weighted_screen_sound
#print axioms guarded_product_window
#print axioms quotient_correction
#print axioms residue_necessary
#print axioms digit_bounds
end BB6.Agent46WindowScreen
