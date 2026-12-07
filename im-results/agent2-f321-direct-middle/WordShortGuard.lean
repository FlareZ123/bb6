import WordEncoding
namespace BB6.Agent2F321WordAffine
def interiorLegal : List Letter → Int×Int → Prop
 | [], _ => True
 | l::w, z =>
   (2≤z.1 ∧ 3≤z.2) ∧
   (match l with
     | .high => z.2+1≤z.1
     | .far => 3*z.1≤z.2) ∧
   interiorLegal w (step l z)

theorem short_guard (w : List Letter) (z : Int×Int) (B : Int) (hB : 8≤B)
    (hx : B*2^wordWeight w≤(run w z).1)
    (hy : B*2^wordWeight w≤(run w z).2) :
    B≤z.1 ∧ B≤z.2 ∧ interiorLegal w z := by
  induction w generalizing z B with
  | nil => simpa [wordWeight,run,interiorLegal] using And.intro hx (And.intro hy True.intro)
  | cons l w ih =>
    simp only [wordWeight,List.map_cons,List.sum_cons,Int.pow_add] at hx hy
    change B*(2^bitWeight l*2^wordWeight w)≤(run w (step l z)).1 at hx
    change B*(2^bitWeight l*2^wordWeight w)≤(run w (step l z)).2 at hy
    rw [←Int.mul_assoc] at hx hy
    have hh : 8≤B*2^bitWeight l := by cases l <;> simp [bitWeight] <;> omega
    obtain ⟨h1,h2,h3⟩ := ih (step l z) (B*2^bitWeight l) hh hx hy
    cases l <;> simp only [step,bitWeight,Int.reducePow,Prod.fst,Prod.snd] at h1 h2
    · refine ⟨by omega,by omega,⟨by omega,by omega⟩,by omega,h3⟩
    · refine ⟨by omega,by omega,⟨by omega,by omega⟩,by omega,h3⟩

theorem short_power_guard (w : List Letter) (z : Int×Int) (m : Nat)
    (hw : wordWeight w+2≤m)
    (hx : 2*2^m≤(run w z).1) (hy : 2*2^m≤(run w z).2) :
    8≤z.1 ∧ 8≤z.2 ∧ interiorLegal w z := by
  apply short_guard w z 8 (by decide)
  all_goals
    have hm : 2^(wordWeight w+2)≤(2:Int)^m :=
      by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hw)
    rw [Int.pow_add,show (2:Int)^2=4 by decide] at hm
    omega

/-- Two scalar inequalities suffice to recognize the terminal Middle
region; no intermediate guard needs testing in the short-weight region. -/
def lowerMiddle (c : Coeff) (C P L : Int) : Int :=
  (16+7*(c.p+c.q)*C-32*c.p)*P+(2*c.p-1)*L-7*c.offset+7*c.p*c.cost-14*c.p
def upperMiddle (c : Coeff) (C P L : Int) : Int :=
  (64*c.p-16-7*(c.p+c.q)*C)*P-(4*c.p-1)*L+7*c.offset-7*c.p*c.cost-14*c.p

theorem middle_margins {w : List Letter} {x C P L U V : Int}
    (hr : run w (x,C*P)=(U,V))
    (ht : 7*U+L=16*P) :
    (U+2≤V ∧ V+2<3*U) ↔
      0≤lowerMiddle (coeffs w) C P L ∧ 0<upperMiddle (coeffs w) C P L := by
  let c := coeffs w
  have hp : 0<c.p := by dsimp [c]; have hh := (coeff_pos w).1; omega
  have he := (run_formula w x (C*P)).symm.trans hr
  have hu := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  change c.p*x-c.q*(C*P)+c.offset=U at hu
  change x+C*P+c.cost-(c.p*x-c.q*(C*P)+c.offset)=V at hv
  rw [hu] at hv
  have hrank : 7*c.p*(U+V)=(16+7*(c.p+c.q)*C)*P-L-7*c.offset+7*c.p*c.cost := by
    have hu7 := congrArg (7*·) hu
    have hv7 := congrArg (7*c.p*·) hv
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc] at hu7 hv7 ⊢
    omega
  have htp := congrArg (c.p*·) ht
  simp only [Int.mul_add] at htp
  have h1 : lowerMiddle c C P L=7*c.p*(V-U-2) := by
    unfold lowerMiddle
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.one_mul] at hrank htp ⊢
    rw [show c.p*(7*U)=7*(c.p*U) by ac_rfl,
        show c.p*(16*P)=16*(c.p*P) by ac_rfl] at htp
    omega
  have h2 : upperMiddle c C P L=7*c.p*(3*U-V-2) := by
    unfold upperMiddle
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.one_mul] at hrank htp ⊢
    rw [show c.p*(7*U)=7*(c.p*U) by ac_rfl,
        show c.p*(16*P)=16*(c.p*P) by ac_rfl] at htp
    rw [show c.p*(3*U)=3*(c.p*U) by ac_rfl]
    omega
  change (_ ∧ _) ↔ 0≤lowerMiddle c C P L ∧ 0<upperMiddle c C P L
  rw [h1,h2]
  have hpos : 0<7*c.p := by omega
  constructor
  · intro ⟨hl,hu⟩
    exact ⟨Int.mul_nonneg (by omega : 0≤7*c.p) (by omega),
      Int.mul_pos hpos (by omega)⟩
  · intro ⟨hl,hu⟩
    have hh := Int.le_of_mul_le_mul_left (show (7*c.p)*0≤(7*c.p)*(V-U-2) by simpa using hl) hpos
    have hh2 := Int.lt_of_mul_lt_mul_left (show (7*c.p)*0<(7*c.p)*(3*U-V-2) by simpa using hu) (by omega)
    omega

#print axioms middle_margins
#print axioms short_guard
#print axioms short_power_guard
end BB6.Agent2F321WordAffine
