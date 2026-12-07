import WordAffine

namespace BB6.Agent2F321WordAffine

/-- An arbitrary word has a final Far run and a core which is empty
or ends in High. The core coefficient is therefore odd. -/
theorem trailing_far_decomposition (w : List Letter) :
    ∃ v t, w=v++List.replicate t .far ∧
      (v=[] ∨ ∃ u, v=u++[.high]) := by
  induction w with
  | nil => exact ⟨[],0,rfl,Or.inl rfl⟩
  | cons l w ih =>
    obtain ⟨v,t,hw,hv⟩ := ih
    rcases hv with rfl | ⟨u,rfl⟩
    · simp only [List.nil_append] at hw
      subst w
      cases l with
      | high => exact ⟨[.high],t,rfl,Or.inr ⟨[],rfl⟩⟩
      | far => exact ⟨[],t+1,rfl,Or.inl rfl⟩
    · refine ⟨l::(u++[.high]),t,?_,Or.inr ⟨l::u,rfl⟩⟩
      rw [hw]
      rfl

theorem core_odd {v : List Letter} (hv : v=[] ∨ ∃ u, v=u++[.high]) :
    (coeffs v).p%2=1 := by
  rcases hv with rfl | ⟨u,rfl⟩
  · decide
  · exact high_final_odd u

/-- Final Far moves multiply all three first-coordinate coefficients
by exactly four, even when the earlier word is arbitrary. -/
theorem far_tail_coeff (v : List Letter) (t : Nat) :
    let w := v++List.replicate t .far
    let B : Int := 2^(2*t)
    (coeffs w).p=B*(coeffs v).p ∧
    (coeffs w).q=B*(coeffs v).q ∧
    (coeffs w).offset=B*(coeffs v).offset := by
  induction t with
  | zero => simp
  | succ t ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ',←List.append_assoc,coeffs_snoc]
    simp only [advance]
    obtain ⟨hp,hq,hf⟩ := ih
    rw [hp,hq,hf,show 2*(t+1)=2*t+2 by omega,Int.pow_add,show (2:Int)^2=4 by decide]
    constructor
    · ac_rfl
    constructor <;> ac_rfl

private theorem two_dvd_two {n m : Nat} (h : n≤m) :
    (2:Int)^n ∣ (2:Int)^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1 <;> omega

/-- At a positive low target L strictly below the high power,
the final Far scale divides L and is smaller than the high scale.
The remaining core equation has lost only 2*t dyadic bits. -/
theorem strip_far_target {v : List Letter} {t m : Nat} {X H C L : Int}
    (hL : 0<L) (hLm : L<2^m)
    (he : let w := v++List.replicate t .far
      7*(coeffs w).p*X+(L+7*(coeffs w).p*H+7*(coeffs w).offset)=
        (16+7*((coeffs w).p+(coeffs w).q)*C)*2^m) :
    2*t<m ∧ (2:Int)^(2*t)∣L ∧
      7*(coeffs v).p*X+(L/2^(2*t)+7*(coeffs v).p*H+7*(coeffs v).offset)=
        (16+7*2^(2*t)*((coeffs v).p+(coeffs v).q)*C)*2^(m-2*t) := by
  dsimp only at he
  obtain ⟨hp,hq,hf⟩ := far_tail_coeff v t
  rw [hp,hq,hf] at he
  let B : Int := 2^(2*t)
  let p := (coeffs v).p
  let q := (coeffs v).q
  let f := (coeffs v).offset
  change 7*(B*p)*X+(L+7*(B*p)*H+7*(B*f))=(16+7*(B*p+B*q)*C)*2^m at he
  have he' : 16*2^m-L=B*(7*p*X+7*p*H+7*f-7*(p+q)*C*2^m) := by
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_assoc] at he ⊢
    rw [show B*(7*(p*X))=7*(B*(p*X)) by ac_rfl,
        show B*(7*(p*H))=7*(B*(p*H)) by ac_rfl,
        show B*(7*f)=7*(B*f) by ac_rfl,
        show B*(7*(p*(C*2^m)))=7*(B*(p*(C*2^m))) by ac_rfl,
        show B*(7*(q*(C*2^m)))=7*(B*(q*(C*2^m))) by ac_rfl]
    omega
  have hdiv : B∣16*2^m-L := ⟨_,he'⟩
  have hlt : 2*t<m := by
    by_cases hn : 2*t<m
    · exact hn
    exfalso
    have hh : (2:Int)^m∣16*2^m-L :=
      Int.dvd_trans (two_dvd_two (by omega : m≤2*t)) hdiv
    have h16 : (2:Int)^m∣16*2^m := Int.dvd_mul_left _ _
    have hl := Int.dvd_sub h16 hh
    rw [show (16*2^m:Int)-(16*2^m-L)=L by omega] at hl
    have hz := Int.emod_eq_zero_of_dvd hl
    rw [Int.emod_eq_of_lt (by omega) hLm] at hz
    omega
  have hd : B∣L := by
    have h16 : B∣16*2^m := Int.dvd_trans (two_dvd_two (by omega : 2*t≤m)) (Int.dvd_mul_left _ _)
    have hh := Int.dvd_sub h16 hdiv
    rw [show (16*2^m:Int)-(16*2^m-L)=L by omega] at hh
    exact hh
  refine ⟨hlt,hd,?_⟩
  have hpow : (2:Int)^m=B*2^(m-2*t) := by
    unfold B
    rw [←Int.pow_add]
    congr 1 <;> omega
  have hlow : L=B*(L/B) := by
    rw [Int.mul_comm,Int.ediv_mul_cancel hd]
  rw [hpow] at he
  conv at he => lhs; arg 2; arg 1; arg 1; rw [hlow]
  have hlhs : 7*(B*p)*X+(B*(L/B)+7*(B*p)*H+7*(B*f)) =
      B*(7*p*X+(L/B+7*p*H+7*f)) := by
    simp only [Int.mul_add,Int.mul_assoc]
    rw [show 7*(B*(p*X))=B*(7*(p*X)) by ac_rfl,
      show 7*(B*(p*H))=B*(7*(p*H)) by ac_rfl,
      show 7*(B*f)=B*(7*f) by ac_rfl]
  rw [hlhs] at he
  have hrhs : (16+7*(B*p+B*q)*C)*(B*2^(m-2*t))=
      B*((16+7*B*(p+q)*C)*2^(m-2*t)) := by
    rw [←Int.mul_add,←Int.mul_assoc 7 B]
    ac_rfl
  rw [hrhs] at he
  have hB : B≠0 := by unfold B; exact Int.ne_of_gt (Int.pow_pos (by decide))
  exact Int.eq_of_mul_eq_mul_left hB he


/-- Odd signed coefficients can be cancelled from a dyadic divisor. -/
theorem cancel_odd_int {p z : Int} {n : Nat}
    (hp : 0≤p) (ho : p%2=1) (hd : (2:Int)^n∣p*z) :
    (2:Int)^n∣z := by
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow,show (2:Int).natAbs=2 by decide,Int.natAbs_mul] at hh
  have ho' : p.natAbs%2=1 := by
    have hc := Int.natAbs_of_nonneg hp
    have hm := congrArg (·%2) hc
    rw [ho] at hm
    have hcast := Int.natCast_emod p.natAbs 2
    omega
  have hc : Nat.Coprime 2 p.natAbs := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec,ho',Nat.gcd_one_left]
  have hz := (hc.pow_left n).dvd_of_dvd_mul_left hh
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,show (2:Int).natAbs=2 by decide]
  exact hz

/-- A low candidate can be tested using only the odd core and the
small reduced target offset. It transfers every bit up to m-2*t,
independently of the number of earlier High/Far alternations. -/
theorem core_window {v : List Letter} {t m n : Nat} {X H C L low : Int}
    (hv : v=[] ∨ ∃ u, v=u++[.high]) (hL : 0<L) (hLm : L<2^m)
    (he : let w := v++List.replicate t .far
      7*(coeffs w).p*X+(L+7*(coeffs w).p*H+7*(coeffs w).offset)=
        (16+7*((coeffs w).p+(coeffs w).q)*C)*2^m)
    (hn : n+2*t≤m)
    (hl : (coeffs v).p*low%2^n=
      (L/2^(2*t)+7*(coeffs v).p*H+7*(coeffs v).offset)%2^n) :
    (2:Int)^n∣7*X+low := by
  obtain ⟨_,_,hh⟩ := strip_far_target hL hLm he
  let p := (coeffs v).p
  let K := L/2^(2*t)+7*p*H+7*(coeffs v).offset
  change p*low%2^n=K%2^n at hl
  change 7*p*X+K=(16+7*2^(2*t)*(p+(coeffs v).q)*C)*2^(m-2*t) at hh
  have hdiv : (2:Int)^n∣7*p*X+K := by
    rw [hh]
    exact Int.dvd_trans (two_dvd_two (by omega : n≤m-2*t)) (Int.dvd_mul_left _ _)
  have heq : (2:Int)^n∣p*low-K :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hl)
  have hz := Int.dvd_add hdiv heq
  have hfact : (7*p*X+K)+(p*low-K)=p*(7*X+low) := by
    rw [Int.mul_add,←Int.mul_assoc,Int.mul_comm p 7]
    omega
  rw [hfact] at hz
  exact cancel_odd_int (by have hp := (coeff_pos v).1; omega) (core_odd hv) hz

/-- The lost precision is logarithmic in the small target offset. -/
theorem far_tail_log {v : List Letter} {t m : Nat} {X H C : Int} {L : Nat}
    (hL : 0<L) (hLm : (L:Int)<2^m)
    (he : let w := v++List.replicate t .far
      7*(coeffs w).p*X+((L:Int)+7*(coeffs w).p*H+7*(coeffs w).offset)=
        (16+7*((coeffs w).p+(coeffs w).q)*C)*2^m) :
    2*t≤L.log2 := by
  obtain ⟨_,hd,_⟩ := strip_far_target (by omega : 0<(L:Int)) hLm he
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow,show (2:Int).natAbs=2 by decide,Int.natAbs_natCast] at hh
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_of_dvd hL hh)


/-- Low-only dyadic inverse by bit lifting. For odd p this never needs
the high target power 2^m or any astronomical source configuration. -/
def lowInverse (p K : Int) : Nat → Int
  | 0 => 0
  | n+1 =>
      let z := lowInverse p K n
      if ((p*z-K)/2^n)%2=0 then z else z+2^n

theorem lowInverse_spec {p K : Int} (ho : p%2=1) (n : Nat) :
    0≤lowInverse p K n ∧ lowInverse p K n<2^n ∧
      (p*lowInverse p K n)%2^n=K%2^n := by
  induction n with
  | zero => simp [lowInverse]
  | succ n ih =>
    obtain ⟨hl,hu,he⟩ := ih
    let z := lowInverse p K n
    change 0≤z at hl
    change z<2^n at hu
    change p*z%2^n=K%2^n at he
    have hdiv : (2:Int)^n∣p*z-K :=
      Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
    let b := (p*z-K)/2^n
    have hb : p*z-K=2^n*b := by
      unfold b
      calc
        p*z-K=((p*z-K)/2^n)*2^n := (Int.ediv_mul_cancel hdiv).symm
        _=2^n*((p*z-K)/2^n) := Int.mul_comm _ _
    have hpow : (2:Int)^(n+1)=2^n*2 := Int.pow_succ _ _
    have hp : (0:Int)<2^n := Int.pow_pos (by decide)
    rw [lowInverse]
    change 0≤(if b%2=0 then z else z+2^n) ∧
      (if b%2=0 then z else z+2^n)<2^(n+1) ∧
      p*(if b%2=0 then z else z+2^n)%2^(n+1)=K%2^(n+1)
    by_cases h : b%2=0
    · simp only [ite_eq_left h]
      refine ⟨hl,by rw [hpow]; omega,?_⟩
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      obtain ⟨q,hq⟩ := Int.dvd_iff_emod_eq_zero.mpr h
      rw [hb,hq,hpow,←Int.mul_assoc]
      exact Int.dvd_mul_right _ _
    · simp only [ite_eq_right h]
      refine ⟨by omega,by rw [hpow]; omega,?_⟩
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      have hh : (b+p)%2=0 := by omega
      obtain ⟨q,hq⟩ := Int.dvd_iff_emod_eq_zero.mpr hh
      have hx : p*(z+2^n)-K=2^n*(b+p) := by
        rw [Int.mul_add,Int.mul_comm p (2^n),Int.mul_add]
        omega
      rw [hx,hq,hpow,←Int.mul_assoc]
      exact Int.dvd_mul_right _ _

/-- The canonical nonnegative residue is unique below the modulus. -/
theorem lowInverse_unique {p K low : Int} (hp : 0≤p) (ho : p%2=1)
    (n : Nat) (hl : 0≤low) (hu : low<2^n)
    (he : p*low%2^n=K%2^n) : low=lowInverse p K n := by
  obtain ⟨h0,h1,h2⟩ := lowInverse_spec (K:=K) ho n
  have hh : p*low%2^n=p*lowInverse p K n%2^n := he.trans h2.symm
  have hd : (2:Int)^n∣p*(low-lowInverse p K n) := by
    rw [Int.mul_sub]
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
  have hc := Int.emod_eq_zero_of_dvd (cancel_odd_int hp ho hd)
  have hr := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hc
  rw [Int.emod_eq_of_lt hl hu,Int.emod_eq_of_lt h0 h1] at hr
  exact hr

#print axioms lowInverse_spec
#print axioms lowInverse_unique

#print axioms cancel_odd_int
#print axioms core_window
#print axioms far_tail_log
#print axioms trailing_far_decomposition
#print axioms core_odd
#print axioms far_tail_coeff
#print axioms strip_far_target

end BB6.Agent2F321WordAffine
