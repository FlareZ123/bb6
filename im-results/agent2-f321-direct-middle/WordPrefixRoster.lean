import WordCompose
import WordOffset
namespace BB6.Agent2F321WordAffine

/-- A prefix whose first letter is Far occupies the upper three
quarters of the binary coefficient range. -/
theorem prefix_three_quarters (w : List Letter) :
    3*(2:Int)^wordWeight (.far::w)≤4*((coeffs (.far::w)).p-1) := by
  have aux (w : List Letter) (c : Coeff) (D : Int)
      (hp : 3*D≤4*(c.p-1)) :
      3*(2:Int)^wordWeight w*D≤4*((w.foldl advance c).p-1) := by
    induction w generalizing c D with
    | nil => simpa [wordWeight] using hp
    | cons l w ih =>
      rw [List.foldl_cons]
      have h1 : 3*(2^bitWeight l*D)≤4*((advance c l).p-1) := by
        cases l <;> simp only [bitWeight,Int.reducePow,advance] <;> omega
      have hh := ih (advance c l) (2^bitWeight l*D) h1
      simp only [wordWeight,List.map_cons,List.sum_cons,Int.pow_add]
      change 3*(2^bitWeight l*2^wordWeight w)*D≤4*((w.foldl advance (advance c l)).p-1)
      rw [show 3*(2^bitWeight l*2^wordWeight w)*D=3*2^wordWeight w*(2^bitWeight l*D) by ac_rfl]
      exact hh
  have hh := aux w (advance initial .far) 4 (by decide)
  change 3*(2:Int)^wordWeight (.far::w)≤4*((w.foldl advance (advance initial .far)).p-1)
  simp only [wordWeight,List.map_cons,List.sum_cons,bitWeight,Int.pow_add,Int.reducePow]
  change 3*(4*2^wordWeight w)≤4*((w.foldl advance (advance initial .far)).p-1)
  rw [show (3:Int)*(4*2^wordWeight w)=3*2^wordWeight w*4 by ac_rfl]
  exact hh

/-- Uniform arithmetic interval for all completions of one sufficiently
long Far-leading prefix. The interval has width three, not exponential
in the target power or in the completion length. -/
theorem prefix_interval_arithmetic {p p0 E D C P B L f : Int}
    (hP : 1≤P) (hC : 0≤C ∧ C≤8) (hL : 0<L ∧ L<P)
    (hE : 1≤E) (hD : 32*P≤D) (hp0 : 24*P≤p0)
    (hp : 0<p) (h3 : 3*(E*D)≤4*p)
    (hlo : E*(p0-1)≤p) (hhi : p≤E*p0)
    (hf : -2*p<f ∧ f≤0)
    (he : 7*p*B=(16+7*(E*D)*C)*P-L-7*f) :
    D*C*P≤p0*B ∧ p0*(B-3)<D*C*P := by
  let R := D*C*P
  have hR : 0≤R := Int.mul_nonneg (Int.mul_nonneg (by omega) hC.1) (by omega)
  have he' : 7*p*B=7*E*R+16*P-L-7*f := by
    dsimp [R]
    rw [Int.add_mul,show 7*(E*D)*C*P=7*E*(D*C*P) by ac_rfl] at he
    omega
  have hER : 0≤7*E*R := Int.mul_nonneg (by omega) hR
  have hB : 0≤B := by
    by_cases hn : 0≤B
    · exact hn
    have hh := Int.mul_neg_of_pos_of_neg (show 0<7*p by omega) (by omega : B<0)
    omega
  have h1 := Int.mul_le_mul_of_nonneg_right hhi hB
  have h1' : p*B≤E*(p0*B) := by simpa only [Int.mul_assoc] using h1
  have hlow : R≤p0*B := by
    have hh : E*R≤E*(p0*B) := by
      rw [show 7*E*R=7*(E*R) by ac_rfl,Int.mul_assoc] at he'
      omega
    exact Int.le_of_mul_le_mul_left hh (by omega)
  have hC8 : (E*D)*C≤(E*D)*8 :=
    Int.mul_le_mul_of_nonneg_left hC.2 (Int.mul_nonneg (by omega) (by omega))
  have hC8' : (E*D)*C≤8*(E*D) := by simpa only [Int.mul_comm _ (8:Int)] using hC8
  have hED : 32≤E*D := by
    have hh := Int.mul_le_mul_of_nonneg_right hE (show 0≤D by omega)
    rw [Int.one_mul] at hh
    omega
  have hcoef : 16+7*(E*D)*C≤76*p := by
    rw [Int.mul_assoc]
    omega
  have hco := Int.mul_le_mul_of_nonneg_right hcoef (show 0≤P by omega)
  have h7 : 7*p*(B-2)<76*p*P := by
    rw [Int.mul_sub,show 7*p*2=14*p by omega]
    omega
  have hBsmall : B-2<11*P := by
    have hh : p*(7*(B-2))<p*(77*P) := by
      rw [show p*(7*(B-2))=7*p*(B-2) by ac_rfl,
          show p*(77*P)=77*(p*P) by ac_rfl]
      rw [show 76*p*P=76*(p*P) by ac_rfl] at h7
      have hpp := Int.mul_pos hp (by omega : 0<P)
      omega
    have hh2 := Int.lt_of_mul_lt_mul_left hh (by omega : 0≤p)
    omega
  let delta := E*p0-p
  have hdel : 0≤delta ∧ delta≤E := by
    dsimp [delta]
    rw [Int.mul_sub,Int.mul_one] at hlo
    omega
  have hdelta : delta*(B-2)≤E*(11*P) := by
    have hh := Int.mul_le_mul_of_nonneg_left (show B-2≤11*P by omega) hdel.1
    exact Int.le_trans hh (Int.mul_le_mul_of_nonneg_right hdel.2 (by omega))
  have hupper : 7*E*(p0*(B-2))<7*E*R+16*P+7*(E*(11*P)) := by
    have hh : E*(p0*(B-2))=p*(B-2)+delta*(B-2) := by
      dsimp [delta]
      rw [Int.sub_mul,←Int.mul_assoc]
      omega
    rw [Int.mul_assoc,hh,Int.mul_add,Int.mul_sub,show p*2=2*p by ac_rfl]
    rw [Int.mul_assoc] at he'
    omega
  have hEP : P≤E*P := by
    have hh := Int.mul_le_mul_of_nonneg_right hE (show 0≤P by omega)
    simpa using hh
  have hEp : 24*(E*P)≤E*p0 := by
    have hh := Int.mul_le_mul_of_nonneg_left hp0 (show 0≤E by omega)
    rw [show E*(24*P)=24*(E*P) by ac_rfl] at hh
    exact hh
  have hbound : 16*P+7*(E*(11*P))<7*(E*p0) := by
    rw [show E*(11*P)=11*(E*P) by ac_rfl]
    omega
  have hlast : (7*E)*(p0*(B-3))<(7*E)*R := by
    rw [Int.mul_sub,Int.mul_sub,show 7*E*(p0*3)=21*(E*p0) by ac_rfl]
    simp only [Int.mul_assoc,Int.mul_sub] at hupper
    rw [show 7*(E*(p0*2))=14*(E*p0) by ac_rfl] at hupper
    rw [Int.mul_assoc,Int.mul_assoc]
    omega
  exact ⟨hlow,Int.lt_of_mul_lt_mul_left hlast (by omega)⟩

theorem wordWeight_append (u v : List Letter) :
    wordWeight (u++v)=wordWeight u+wordWeight v := by
  simp [wordWeight,List.map_append,List.sum_append]

/-- Every completion of a long prefix has its shifted incoming anchor
plus leading-High offset in the same interval of width three. -/
theorem long_prefix_interval {u v : List Letter} {m : Nat} {C x U V L : Int}
    (hC : 0≤C ∧ C≤8) (hL : 0<L ∧ L<(2:Int)^m)
    (hlen : m+5≤wordWeight (.far::u))
    (hr : run ((.far::u)++v) (x,C*2^m)=(U,V))
    (ht : 7*U+L=16*2^m) :
    let a := coeffs (.far::u)
    let D : Int := 2^wordWeight (.far::u)
    D*C*2^m≤a.p*(x+C*2^m) ∧ a.p*(x+C*2^m-3)<D*C*2^m := by
  let a := coeffs (.far::u)
  let b := coeffs v
  let c := coeffs ((.far::u)++v)
  let D : Int := 2^wordWeight (.far::u)
  let E : Int := 2^wordWeight v
  let P : Int := 2^m
  have hP : 1≤P := Int.pow_pos (by decide)
  have hE : 1≤E := Int.pow_pos (by decide)
  have hD : 32*P≤D := by
    have hh : (2:Int)^(m+5)≤(2:Int)^wordWeight (.far::u) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hlen)
    rw [Int.pow_add,show (2:Int)^5=32 by decide,Int.mul_comm] at hh
    exact hh
  have hp0 : 24*P≤a.p := by
    have hh := prefix_three_quarters u
    change 3*D≤4*(a.p-1) at hh
    omega
  have hp : 0<c.p := by have hh := (coeff_pos ((.far::u)++v)).1; exact hh
  have hsum : c.p+c.q=E*D := by
    dsimp [c,E,D]
    rw [coefficient_sum]
    change (2:Int)^wordWeight ((.far::u)++v)=2^wordWeight v*2^wordWeight (.far::u)
    rw [wordWeight_append,Int.pow_add,Int.mul_comm]
  have h3 : 3*(E*D)≤4*c.p := by
    have hh := prefix_three_quarters (u++v)
    change 3*(2:Int)^wordWeight ((.far::u)++v)≤4*(c.p-1) at hh
    rw [wordWeight_append,Int.pow_add] at hh
    change 3*(D*E)≤4*(c.p-1) at hh
    rw [Int.mul_comm D E] at hh
    omega
  have hc : c.p=E*(a.p-1)+b.p := (append_scale (.far::u) v).1
  have hb : 1≤b.p ∧ b.p≤E := by
    have hpos := coeff_pos v
    have hs := coefficient_sum v
    change 1≤b.p ∧ 0≤b.q at hpos
    change b.p+b.q=E at hs
    omega
  have hlo : E*(a.p-1)≤c.p := by omega
  have hhi : c.p≤E*a.p := by
    rw [Int.mul_sub,Int.mul_one] at hc
    omega
  have hf : -2*c.p<c.offset ∧ c.offset≤0 := by
    have hh := far_offset (u++v)
    change 6≤c.cost ∧ c.offset≤0 ∧ c.cost+2≤c.offset+2*c.p at hh
    omega
  have he := target_equation (w:=(.far::u)++v) (A:=x+C*P) (H:=0)
    (W:=C*P) (C:=C) (P:=P) (U:=U) (V:=V) (L:=L) rfl
    (by simpa only [Int.add_zero,Int.add_sub_cancel] using hr) ht
  change 7*c.p*(x+C*P)+(L+7*c.p*0+7*c.offset)=(16+7*(c.p+c.q)*C)*P at he
  rw [hsum] at he
  have he' : 7*c.p*(x+C*P)=(16+7*(E*D)*C)*P-L-7*c.offset := by omega
  exact prefix_interval_arithmetic hP hC hL hE hD hp0 hp h3 hlo hhi hf he'

/-- The interval contains at most three consecutive integral values;
this is the actual executable roster. -/
theorem interval_three {a R B : Int} (ha : 0<a)
    (h1 : R≤a*B) (h2 : a*(B-3)<R) :
    B=(R+a-1)/a ∨ B=(R+a-1)/a+1 ∨ B=(R+a-1)/a+2 := by
  let n := (R+a-1)/a
  have hn := Int.mul_ediv_add_emod (R+a-1) a
  have hm0 := Int.emod_nonneg (R+a-1) (by omega : a≠0)
  have hm1 := Int.emod_lt_of_pos (R+a-1) ha
  change a*n+(R+a-1)%a=R+a-1 at hn
  have hl : n≤B := by
    by_cases h : n≤B
    · exact h
    have hh := Int.mul_le_mul_of_nonneg_left (show B+1≤n by omega) (by omega : 0≤a)
    rw [Int.mul_add,Int.mul_one] at hh
    omega
  have hu : B<n+3 := by
    apply Int.lt_of_mul_lt_mul_left _ (by omega : 0≤a)
    rw [Int.mul_add,Int.mul_sub] at *
    omega
  change B=n ∨ B=n+1 ∨ B=n+2
  omega

#print axioms long_prefix_interval
#print axioms interval_three
#print axioms prefix_three_quarters
#print axioms prefix_interval_arithmetic
end BB6.Agent2F321WordAffine
