import Lean

namespace BB6.Agent10.HighLossTriple

/-- Eliminate the common seam variable from two successive ordinary
    signed residue transitions. -/
theorem eliminate (v a a' s s' q q' q'' W' W'' d d' : Int)
    (h1 : a*W'*q'=(s-a)*v+s*q-2*d*a)
    (h2 : a'*W''*q''=(s'-a')*(v+2*d)+s'*q'-2*d'*a') :
    (s-a)*a'*W''*q''-(s'-a')*a*W'*q' =
      (s-a)*s'*q'-(s'-a')*s*q+2*d*s*(s'-a')-2*d'*a'*(s-a) := by
  grind

/-- If a common large dyadic modulus divides two left sides, the
    small elimination residue must vanish exactly. -/
theorem small_elimination (v a a' s s' q q' q'' W' W'' d d' p : Int)
    (h1 : a*W'*q'=(s-a)*v+s*q-2*d*a)
    (h2 : a'*W''*q''=(s'-a')*(v+2*d)+s'*q'-2*d'*a')
    (hp1 : p ∣ W') (hp2 : p ∣ W'')
    (hsmall : ((s-a)*s'*q'-(s'-a')*s*q+2*d*s*(s'-a')-2*d'*a'*(s-a)).natAbs < p.natAbs) :
    (s-a)*s'*q'-(s'-a')*s*q+2*d*s*(s'-a')-2*d'*a'*(s-a) = 0 := by
  have hleft : p ∣ (s-a)*a'*W''*q'' :=
    Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hp2)
  have hright : p ∣ (s'-a')*a*W'*q' :=
    Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hp1)
  have hd := Int.dvd_sub hleft hright
  rw [eliminate v a a' s s' q q' q'' W' W'' d d' h1 h2] at hd
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall

private theorem three_cancel (a x : Int) (ha : a%3≠0) (h : (3:Int)∣a*x) : (3:Int)∣x := by
  rw [Int.dvd_iff_emod_eq_zero] at h ⊢
  rw [Int.mul_emod] at h
  have ha1 : a%3=1 ∨ a%3=2 := by omega
  rcases ha1 with ha1|ha1 <;> rw [ha1] at h <;> omega

private theorem pow3_cancel (n : Nat) (a x : Int)
    (ha : a%3≠0) (h : (3:Int)^n∣a*x) : (3:Int)^n∣x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have h3 : (3:Int)∣a*x := by
        apply Int.dvd_trans _ h
        rw [Int.pow_succ]
        exact Int.dvd_mul_left _ _
      obtain ⟨z,hz⟩ := three_cancel a x ha h3
      obtain ⟨y,hy⟩ := h
      rw [hz,Int.pow_succ] at hy
      have he : a*z=(3:Int)^n*y := by grind
      obtain ⟨b,hb⟩ := ih z ⟨y,he⟩
      refine ⟨b,?_⟩
      rw [hz,hb,Int.pow_succ]
      ac_rfl

private theorem pow2_unit (n : Nat) : (2:Int)^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Int.pow_succ,Int.mul_emod]
      have h : (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by omega
      rcases h with h|h <;> rw [h] <;> decide

private theorem pow3_mod (n : Nat) : (3:Int)^(n+1)%3=0 := by
  rw [Int.pow_succ,Int.mul_emod]
  simp

private theorem pow2_three_gap (n : Nat) : ((3:Int)^(n+1)-(2:Int)^(n+1))%3≠0 := by
  rw [Int.sub_emod,pow3_mod]
  have hu := pow2_unit (n+1)
  omega

private theorem mul_unit (x y : Int) (hx : x%3≠0) (hy : y%3≠0) : (x*y)%3≠0 := by
  rw [Int.mul_emod]
  have hx' : x%3=1 ∨ x%3=2 := by omega
  have hy' : y%3=1 ∨ y%3=2 := by omega
  rcases hx' with h|h <;> rcases hy' with j|j <;> rw [h,j] <;> decide

/-- A vanishing elimination residue forces the following level
    advance to absorb a full ternary power from the smaller valuation. -/
theorem zero_forces_ternary_advance (t t' : Nat) (q q' d d' : Int)
    (hz :
      ((3:Int)^(t+1)-(2:Int)^(t+1))*(3:Int)^(t'+1)*q'-
      ((3:Int)^(t'+1)-(2:Int)^(t'+1))*(3:Int)^(t+1)*q+
      2*d*(3:Int)^(t+1)*((3:Int)^(t'+1)-(2:Int)^(t'+1))-
      2*d'*(2:Int)^(t'+1)*((3:Int)^(t+1)-(2:Int)^(t+1))=0) :
    (3:Int)^(min t t'+1)∣d' := by
  let s := (3:Int)^(t+1)
  let s' := (3:Int)^(t'+1)
  let a := (2:Int)^(t+1)
  let a' := (2:Int)^(t'+1)
  let p := (3:Int)^(min t t'+1)
  have hps : p∣s := by
    dsimp [p,s]
    have he : (3:Int)^(t+1)=(3:Int)^(min t t'+1)*(3:Int)^(t-min t t') := by
      rw [←Int.pow_add]
      congr 1
      omega
    rw [he]
    exact Int.dvd_mul_right _ _
  have hps' : p∣s' := by
    dsimp [p,s']
    have he : (3:Int)^(t'+1)=(3:Int)^(min t t'+1)*(3:Int)^(t'-min t t') := by
      rw [←Int.pow_add]
      congr 1
      omega
    rw [he]
    exact Int.dvd_mul_right _ _
  change (s-a)*s'*q'-(s'-a')*s*q+2*d*s*(s'-a')-2*d'*a'*(s-a)=0 at hz
  have h1 : p∣(s-a)*s'*q' := Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hps')
  have h2 : p∣(s'-a')*s*q := Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hps)
  have h3 : p∣2*d*s*(s'-a') := Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hps)
  have hd := Int.dvd_add (Int.dvd_sub h1 h2) h3
  have he : (s-a)*s'*q'-(s'-a')*s*q+2*d*s*(s'-a') = (2*a'*(s-a))*d' := by grind
  rw [he] at hd
  have hu : (2*a'*(s-a))%3≠0 := by
    apply mul_unit (2*a') (s-a)
    · exact mul_unit 2 a' (by decide) (pow2_unit (t'+1))
    · exact pow2_three_gap t
  exact pow3_cancel (min t t'+1) _ d' hu hd

private theorem ternary_gt_linear (t : Nat) : t+2 < 3^(t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+1=t+1+1 by rfl,Nat.pow_succ]
    omega

/-- Under the actual level-increment cap, vanishing requires the
    next valuation to exceed the previous one at an exponential rate. -/
theorem acceleration (t t' d' : Nat)
    (hpos : 0<d') (hcap : d'≤t'+2)
    (hd : (3:Int)^(min t t'+1)∣(d':Int)) :
    t<t' ∧ 3^(t+1)≤t'+2 := by
  have hdN : 3^(min t t'+1)∣d' := by exact_mod_cast hd
  have hl := Nat.le_of_dvd hpos hdN
  have ht : t<t' := by
    by_cases hc : t<t'
    · exact hc
    · have hm : min t t'=t' := Nat.min_eq_right (by omega)
      rw [hm] at hl
      have hbad := ternary_gt_linear t'
      omega
  rw [Nat.min_eq_left (by omega : t≤t')] at hl
  exact ⟨ht,by omega⟩

#print axioms eliminate
#print axioms small_elimination
#print axioms zero_forces_ternary_advance
#print axioms acceleration
end BB6.Agent10.HighLossTriple
