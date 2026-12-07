import WordFiniteRoster
namespace BB6.Agent2F321WordAffine
theorem prefix_interval_general {p p0 E D W P B L f : Int}
    (hP : 1≤P) (hW : 0≤W ∧ W≤8*P) (hL : 0<L ∧ L<P)
    (hE : 1≤E) (hD : 32*P≤D) (hp0 : 24*P≤p0)
    (hp : 0<p) (h3 : 3*(E*D)≤4*p)
    (hlo : E*(p0-1)≤p) (hhi : p≤E*p0)
    (hf : -2*p<f ∧ f≤0)
    (he : 7*p*B=16*P+7*(E*D)*W-L-7*f) :
    D*W≤p0*B ∧ p0*(B-3)<D*W := by
  let R := D*W
  have hR : 0≤R := Int.mul_nonneg (by omega) hW.1
  have he' : 7*p*B=7*E*R+16*P-L-7*f := by
    dsimp [R]
    rw [show 7*(E*D)*W=7*E*(D*W) by ac_rfl] at he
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
  have hED : 32≤E*D := by
    have hh := Int.mul_le_mul_of_nonneg_right hE (show 0≤D by omega)
    rw [Int.one_mul] at hh
    omega
  have hw8 := Int.mul_le_mul_of_nonneg_left hW.2 (Int.mul_nonneg (show 0≤E by omega) (show 0≤D by omega))
  rw [show (E*D)*(8*P)=8*((E*D)*P) by ac_rfl] at hw8
  have hco := Int.mul_le_mul_of_nonneg_right h3 (show 0≤P by omega)
  rw [show 3*(E*D)*P=3*((E*D)*P) by ac_rfl,
      show 4*p*P=4*(p*P) by ac_rfl] at hco
  have h16 := Int.mul_le_mul_of_nonneg_right (show 16≤E*D by omega) (show 0≤P by omega)
  have h7 : 7*p*(B-2)<76*p*P := by
    rw [Int.mul_sub,show 7*p*2=14*p by omega]
    rw [show 7*(E*D)*W=7*((E*D)*W) by ac_rfl] at he
    rw [show 76*p*P=76*(p*P) by ac_rfl]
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

theorem long_prefix_interval_general {u v : List Letter} {m : Nat} {W x U V L : Int}
    (hW : 0≤W ∧ W≤8*(2:Int)^m) (hL : 0<L ∧ L<(2:Int)^m)
    (hlen : m+5≤wordWeight (.far::u))
    (hr : run ((.far::u)++v) (x,W)=(U,V))
    (ht : 7*U+L=16*2^m) :
    let a := coeffs (.far::u)
    let D : Int := 2^wordWeight (.far::u)
    D*W≤a.p*(x+W) ∧ a.p*(x+W-3)<D*W := by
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
  have he := congrArg Prod.fst ((run_formula ((.far::u)++v) x W).symm.trans hr)
  change c.p*x-c.q*W+c.offset=U at he
  have he7 := congrArg (7*·) he
  have he' : 7*c.p*(x+W)=16*P+7*(E*D)*W-L-7*c.offset := by
    rw [←hsum]
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_assoc] at he7 ⊢
    change 7*U+L=16*P at ht
    omega
  exact prefix_interval_general hP hW hL hE hD hp0 hp h3 hlo hhi hf he'

def generalSumCandidate (w : List Letter) (W P L : Int) : Int :=
  let c := coeffs w
  (16*P+7*(c.p+c.q)*W-L-7*c.offset)/(7*c.p)

def generalPrefixCandidates (w : List Letter) (W : Int) : List Int :=
  let p := (coeffs w).p
  let R := (2:Int)^wordWeight w*W
  let a := (R+p-1)/p
  [a,a+1,a+2]

/-- A finite list for all arbitrary-length Far-leading words. The short
candidate ignores integrality of the numerator, harmless for coverage.
The prefix roster intentionally includes impossible completions. -/
def generalFeederSums (m : Nat) (W L : Int) : List Int :=
  (boundedWords (m+6)).flatMap fun w =>
    generalSumCandidate w W (2^m) L ::
      if m+5≤wordWeight w then generalPrefixCandidates w W else []

theorem general_exact_candidate {w : List Letter} {W P L x U V : Int}
    (hr : run w (x,W)=(U,V))
    (ht : 7*U+L=16*P) :
    x+W=generalSumCandidate w W P L := by
  have he := congrArg Prod.fst ((run_formula w x W).symm.trans hr)
  change (coeffs w).p*x-(coeffs w).q*W+(coeffs w).offset=U at he
  have he7 := congrArg (7*·) he
  have he' : 16*P+7*((coeffs w).p+(coeffs w).q)*W-L-7*(coeffs w).offset=
      7*(coeffs w).p*(x+W) := by
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_assoc] at he7 ⊢
    omega
  unfold generalSumCandidate
  dsimp only
  rw [he']
  have hp := (coeff_pos w).1
  rw [Int.mul_comm (7*(coeffs w).p),Int.mul_ediv_cancel _ (by omega)]

theorem general_feeder_roster {w : List Letter} {m : Nat} {W L x U V : Int}
    (hW : 0≤W ∧ W≤8*(2:Int)^m) (hL : 0<L ∧ L<(2:Int)^m)
    (hr : run (.far::w) (x,W)=(U,V))
    (ht : 7*U+L=16*2^m) :
    x+W∈generalFeederSums m W L := by
  unfold generalFeederSums
  rw [List.mem_flatMap]
  by_cases hs : wordWeight (.far::w)≤m+6
  · refine ⟨.far::w,boundedWords_complete _ _ hs,?_⟩
    exact List.mem_cons.mpr (Or.inl (general_exact_candidate hr ht))
  · obtain ⟨a,b,hab,ha1,ha2⟩ := first_crossing (m+5) (.far::w) (by omega)
    cases a with
    | nil => simp [wordWeight] at ha1
    | cons l a =>
      have hl : l=.far := by
        have hh := congrArg List.head? hab
        simp at hh
        exact hh.symm
      subst l
      rw [hab] at hr
      have hh := long_prefix_interval_general hW hL ha1 hr ht
      obtain ⟨h1,h2⟩ := hh
      have hc := interval_three (show 0<(coeffs (.far::a)).p from (coeff_pos _).1) h1 h2
      refine ⟨.far::a,boundedWords_complete _ _ (by omega),?_⟩
      apply List.mem_cons.mpr
      right
      rw [if_pos ha1]
      simpa [generalPrefixCandidates] using hc

#print axioms prefix_interval_general
#print axioms long_prefix_interval_general
#print axioms general_feeder_roster
end BB6.Agent2F321WordAffine
