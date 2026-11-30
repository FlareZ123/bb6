import LongOddEvenReturn

namespace CascadeFastReturn
open CascadeBitSweep
open Agent7EvenParentFatal

private theorem shifted_ratio (v t c : Nat) (hv : 8*c≤v) (hc : 4≤v+c) :
    8*2^t*(v+2*t+c)≤9*3^t*v := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    have hlin : 2*(v+2*(t+1)+c)≤3*(v+2*t+c) := by omega
    calc
      8*2^(t+1)*(v+2*(t+1)+c) = (8*2^t)*(2*(v+2*(t+1)+c)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (8*2^t)*(3*(v+2*t+c)) := Nat.mul_le_mul_left _ hlin
      _ = 3*(8*2^t*(v+2*t+c)) := by ac_rfl
      _ ≤ 3*(9*3^t*v) := Nat.mul_le_mul_left _ ih
      _ = 9*3^(t+1)*v := by rw [Nat.pow_succ]; ac_rfl

/-- Exact resonance at the second odd child leaves no same-level reset
and no outgoing valuation at that second exit. -/
theorem second_odd_resonance_parameters (v u m t b : Nat)
    (hv : 48≤v) (hu : u≤v+2*t+4) (hb : 0<b)
    (heq : 2^(m+t+2)*u=3^(t+1)*(b+(2^(m+1)-1)*v)) :
    m=0 ∧ t=0 := by
  have hm : m=0 := by
    by_cases hm : m=0
    · exact hm
    · let M := 2^m
      have hM : 2≤M := (Nat.pow_le_pow_iff_right (by decide : 1<2)).2 (by omega : 1≤m)
      have hm1 : 2^(m+1)=2*M := by rw [Nat.pow_succ]; dsimp [M]; omega
      have hp : 2^(m+t+2)=4*M*2^t := by
        rw [show m+t+2=2+m+t by omega,Nat.pow_add,Nat.pow_add]
      have hratio : 8*2^t*u≤9*3^t*v :=
        Nat.le_trans (Nat.mul_le_mul_left _ hu) (shifted_ratio v t 4 (by omega) (by omega))
      have hle : 2*(2^(m+t+2)*u)≤9*3^t*(M*v) := by
        rw [hp]
        calc
          _ = M*(8*2^t*u) := by
            rw [show (8:Nat)=2*4 by decide]; ac_rfl
          _ ≤ M*(9*3^t*v) := Nat.mul_le_mul_left _ hratio
          _ = _ := by ac_rfl
      have hmv := Nat.mul_le_mul_right v (show 3*M≤2*(2*M-1) by omega)
      have hmv' : 3*(M*v)≤2*((2*M-1)*v) := by simpa only [Nat.mul_assoc] using hmv
      have hstrict : 3*(M*v)<2*(b+(2*M-1)*v) := by omega
      have hgt : 9*3^t*(M*v)<2*(3^(t+1)*(b+(2^(m+1)-1)*v)) := by
        rw [hm1,Nat.pow_succ]
        calc
          _ = (3^t*3)*(3*(M*v)) := by
            rw [show (9:Nat)=3*3 by decide]; ac_rfl
          _ < (3^t*3)*(2*(b+(2*M-1)*v)) :=
            Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
          _ = _ := by ac_rfl
      rw [heq] at hle
      omega
  have ht : t=0 := by
    by_cases ht : t=0
    · exact ht
    · let q := t-1
      have hq : t=q+1 := by dsimp [q]; omega
      have hcap : u≤v+2*q+6 := by omega
      have he : 2^(t+2)*u=3^(t+1)*(b+v) := by simpa [hm] using heq
      have hratio : 8*2^q*u≤9*3^q*v :=
        Nat.le_trans (Nat.mul_le_mul_left _ hcap) (shifted_ratio v q 6 (by omega) (by omega))
      have hp : 2^(t+2)=8*2^q := by
        rw [hq,show q+1+2=q+3 by omega,Nat.pow_add]; simp [Nat.mul_comm]
      have hp3 : 3^(t+1)=9*3^q := by
        rw [hq,show q+1+1=q+2 by omega,Nat.pow_add]; simp [Nat.mul_comm]
      rw [hp,hp3] at he
      have hgt : 9*3^q*v<9*3^q*(b+v) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      omega
  exact ⟨hm,ht⟩

/-- The zero-valuation original odd reset advances exactly one address. -/
theorem source_odd_zero_valuation_address (h u : Nat)
    (ho : bitOutcome h=some u) (hodd : (h+firstFailIndex h)%2=1)
    (ht : oddExitValuation h=0) : firstFailIndex u=firstFailIndex h+1 := by
  let k := firstFailIndex h
  obtain ⟨d,_,hlo,hhi,hx⟩ := source_odd_factor_band h u ho hodd
  have hlow := bitOutcome_odd_address_increases h u ho hodd
  have hcap := source_odd_address_cap h u ho hodd
  rw [ht] at hcap
  change 2^(oddExitValuation h)*d≤8*2^k-1 at hhi
  change 2*u+5=3^(oddExitValuation h+1)*d at hx
  rw [ht] at hhi hx
  simp at hhi hx
  by_cases hnext : firstFailIndex u=k+1
  · exact hnext
  · have hu : firstFailIndex u=k+2 := by omega
    have hband := firstFailIndex_low u
    rw [hu] at hband
    have hp : 2^(k+2)=4*2^k := by rw [Nat.pow_add]; simp [Nat.mul_comm]
    rw [hp] at hband
    have hlin : k<2^k := Nat.lt_two_pow_self (n:=k)
    omega

/-- Prepared positive residue followed by exactly one additional odd exit and
a successful even exit under the strict budget. -/
theorem source_second_odd_resonance
    (start h u m a C b U z v r : Nat)
    (hJ : 32≤firstFailIndex start) (ha : a≤firstFailIndex start+4)
    (h0 : 2*start+5=2^a*C+b) (hb : 0<b) (hb3 : 3∣b) (hbU : b≤U)
    (hvU : 6*(2*firstFailIndex u+5)≤U)
    (hp : SameLevelPath (firstFailIndex start) start h m)
    (ho : bitOutcome h=some u) (hodd : (h+firstFailIndex h)%2=1)
    (htail : SameLevelPath (firstFailIndex u) u z r)
    (hz : bitOutcome z=some v) (hv : firstFailIndex v=firstFailIndex u+1)
    (hlast : (z+firstFailIndex z)%2=0)
    (hgap : (2^(m+2)*3^(oddExitValuation h))*
      ((U+(2*firstFailIndex u+5))*(2*(2*firstFailIndex u+5)+1))<2^a) :
    m=0 ∧ oddExitValuation h=0 ∧ firstFailIndex u=firstFailIndex start+1 ∧
      3*b=2*firstFailIndex start+13 := by
  let k := firstFailIndex start
  let L := firstFailIndex u
  let t := oddExitValuation h
  let H := m+t+2
  let W := 2^(m+2)*3^t
  let V := 2*L+5
  have hk := same_level_path_last k start h m hp
  have hraise := bitOutcome_odd_address_increases h u ho hodd
  have hcap := source_odd_address_cap h u ho hodd
  change firstFailIndex h=k at hk
  change firstFailIndex h<L at hraise
  change L≤firstFailIndex h+t+2 at hcap
  have hkl : k<L := by omega
  have hs : SourceOddStreak start u H W := by
    simpa only [H,W,t,Nat.zero_add,Nat.one_mul] using
      SourceOddStreak.snoc (SourceOddStreak.nil start) hp ho hodd
  have chain := source_odd_streak_budget_chain (a:=a) (L:=L) hs ha (Nat.le_refl _)
  obtain ⟨C',b',hH,hdec,hbp',hb3',hsize⟩ :=
    odd_budget_chain_exact_residue chain C b U h0 hb hb3 hbU hvU hgap
  obtain ⟨q,hqlo,hqhi,_,heven⟩ := source_ternary_even_exit_deficit_band u z v r htail hz hlast hv
  change V<q at hqlo
  change q≤2*V at hqhi
  change (2*u+5)+2^(r+1)*q=2^(L+4)+V at heven
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 (show a-H≤L+4 by omega)
  rw [hdec,hY] at heven
  have hres := dyadic_even_return_resonance (a-H) (r+1) b' V q C' Y
    hbp' (by dsimp [V]; omega) hqlo hqhi hsize heven
  let B := 3^(t+1)*(b+(2^(m+1)-1)*(2*k+5))
  have heq := odd_level_exit_scaled_eq start h u m hp ho hodd
  have h0' : 2^0*(2*start+5)=2^a*C+b := by simpa using h0
  obtain ⟨C1,hdec1,hB,hW⟩ := odd_numerator_step a V k (2*start+5) (2*u+5)
    0 1 m t C b U ha (by dsimp [V]; omega) h0' (by simpa using hbU)
    (by decide) hvU heq
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] at hdec1 hB hW
  change 2^H*(2*u+5)=2^a*C1+B at hdec1
  change B≤W*U at hB
  change 2^H≤W at hW
  have hpow : 2^a=2^H*2^(a-H) := by rw [←Nat.pow_add,show H+(a-H)=a by omega]
  have hdec2 : 2^H*(2*u+5)=2^a*C'+2^H*V := by
    rw [hdec,hres,Nat.mul_add,←Nat.mul_assoc,←hpow]
  have hgap' : W*((U+V)*(2*V+1))<2^a := hgap
  have hUV : W*(U+V)≤W*((U+V)*(2*V+1)) := by
    have hh := Nat.mul_le_mul_left (W*(U+V)) (show 1≤2*V+1 by omega)
    simpa only [Nat.mul_one,Nat.mul_assoc] using hh
  have hsum := Nat.mul_le_mul_left W (show U≤U+V by omega)
  have hBlt : B<2^a := by omega
  have hVle := Nat.mul_le_mul_right V hW
  have hsum2 := Nat.mul_le_mul_left W (show V≤U+V by omega)
  have hVlt : 2^H*V<2^a := by omega
  have huniq := positive_numerator_unique a C1 C' B (2^H*V) hBlt hVlt (hdec1.symm.trans hdec2)
  have heq' : 2^(m+t+2)*V=3^(t+1)*(b+(2^(m+1)-1)*(2*k+5)) := huniq.symm
  obtain ⟨hm,ht⟩ := second_odd_resonance_parameters (2*k+5) V m t b
    (by omega) (by dsimp [V]; omega) hb heq'
  have ht' : oddExitValuation h=0 := ht
  have hL := source_odd_zero_valuation_address h u ho hodd ht'
  rw [hk] at hL
  change L=k+1 at hL
  rw [hm,ht] at heq'
  simp at heq'
  exact ⟨hm,ht',hL,by dsimp [V] at heq'; omega⟩

private theorem val_bound_linear (J s : Nat) (hJ : 32≤J) (hs : 2^s≤J+2) :
    2*s+8<J := by
  have hbig (n : Nat) : 2*(n+5)+11≤2^(n+5) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+5=n+5+1 by omega,Nat.pow_succ]
      omega
  by_cases h : s<5
  · omega
  · have hh := hbig (s-5)
    rw [show s-5+5=s by omega] at hh
    omega

/-- Full source classification of a cheap gap containing exactly two odd
level exits: both same-level depths vanish, the second valuation vanishes,
and the first valuation divides the shifted closing seam. -/
theorem source_even_parent_two_odd_resonance
    (j a entry h u m h2 u2 m2 z v r : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hp2 : SameLevelPath (firstFailIndex u) u h2 m2)
    (ho2 : bitOutcome h2=some u2) (hodd2 : (h2+firstFailIndex h2)%2=1)
    (htail : SameLevelPath (firstFailIndex u2) u2 z r)
    (hz : bitOutcome z=some v) (hv : firstFailIndex v=firstFailIndex u2+1)
    (hlast : (z+firstFailIndex z)%2=0)
    (hcheap : (j+3)^2*((2^(m2+2)*3^(oddExitValuation h2))*
      ((max (3*(j+3)^2) (6*(2*firstFailIndex u2+5))+(2*firstFailIndex u2+5))*
       (2*(2*firstFailIndex u2+5)+1)))<2^(j+1)) :
    m=0 ∧ m2=0 ∧ oddExitValuation h2=0 ∧
      firstFailIndex u2=firstFailIndex u+1 ∧
      3^(oddExitValuation h+2)∣(2*firstFailIndex u2+11) := by
  obtain ⟨delta,D,P,t,d,htExact,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data_exact j a entry h u m ha hae heven hentry hpath ho hodd
  obtain ⟨prec,b,C,f,e,hprec,hbp,hb3,hbU,hQ,ht,hQlower,hx',hprecEq,hC,hbEq,hdelta,hc,he,hf⟩ :=
    even_parent_exact_decomposition_with_budget (j+1) delta m D P t d hj
      (by omega) hhi hD hDodd hP hfactor
  let L := firstFailIndex u2
  let U := max (3*(j+3)^2) (6*(2*L+5))
  let W := 2^(m2+2)*3^(oddExitValuation h2)
  let V := 2*L+5
  have h0 : 2*u+5=2^prec*C+b := hx.trans hx'
  have hbU' : b≤U := by
    change b≤max (3*(j+3)^2) (6*(2*L+5))
    exact Nat.le_trans (by simpa [show j+1+2=j+3 by omega] using hbU)
      (Nat.le_max_left _ _)
  have hvU : 6*V≤U := Nat.le_max_right _ _
  rw [show j+1+2=j+3 by omega] at hQlower
  have hgap : W*((U+V)*(2*V+1))<2^prec := by
    change (j+3)^2*(W*((U+V)*(2*V+1)))<2^(j+1) at hcheap
    by_cases hh : 2^prec≤W*((U+V)*(2*V+1))
    · have hmul := Nat.mul_le_mul_left ((j+3)^2) hh
      omega
    · omega
  obtain ⟨hm2,ht2,hL,hbval⟩ := source_second_odd_resonance u h2 u2 m2 prec C b U z v r
    (by omega) (by omega) h0 hbp hb3 hbU' hvU hp2 ho2 hodd2 htail hz hv hlast hgap
  have hkh := same_level_path_last (j+1) entry h m hpath
  have hodd' : (h+firstFailIndex h)%2=1 := by simpa only [hkh] using hodd
  have hcap := source_odd_address_cap h u ho hodd'
  have htEq : oddExitValuation h=t := by
    -- The exact source data uses stripTwos of the same P.
    dsimp [oddExitValuation]
    rw [hkh]
    exact htExact.symm
  rw [hkh,htEq] at hcap
  have hJlin := val_bound_linear (j+1) t hj ht
  have hm : m=0 := by
    by_cases hm : m=0
    · exact hm
    · have hpow : 2≤2^m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).2 (by omega : 1≤m)
      have hele := Nat.mul_le_mul_right e hpow
      rw [←hdelta] at hele
      have hlow : j+4≤2^(t+1)*f := by omega
      have hpow23 : 2^(t+1)≤3^(t+1) := Nat.pow_le_pow_left (by decide) _
      have hfLe := Nat.mul_le_mul_right f hpow23
      rw [←hbEq] at hfLe
      omega
  have hdiv : 3^(oddExitValuation h+2)∣(2*firstFailIndex u2+11) := by
    rw [htEq]
    refine ⟨f,?_⟩
    have hmul : 3*b=3^(t+2)*f := by rw [hbEq,show t+2=(t+1)+1 by omega,Nat.pow_succ (a:=3) (n:=t+1)]; ac_rfl
    omega
  exact ⟨hm,hm2,ht2,hL,hdiv⟩

#print axioms source_even_parent_two_odd_resonance
#print axioms second_odd_resonance_parameters
#print axioms source_odd_zero_valuation_address
#print axioms source_second_odd_resonance
/-- One-odd resonance allows only the exceptional depth-one zero valuation
or a depth-zero positive valuation.  The bound uses the exact source band,
not a search over small parameters. -/
theorem one_odd_resonance_parameters (J m t e f v : Nat)
    (hJ : 32≤J) (hlo : J+3≤2^m*e) (hhi : 2^m*e≤2*J+4)
    (he : 2^(t+1)*f+e=2*J+5)
    (hvlo : 2*J+7≤v) (hvhi : v≤2*J+2*t+9)
    (hres : v=3^(t+1)*f) :
    (m=1 ∧ t=0) ∨ (m=0 ∧ 0<t) := by
  have hm : m≤1 := by
    by_cases hm : m≤1
    · exact hm
    · have hpow : 4≤2^m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).2 (by omega : 2≤m)
      have hel := Nat.mul_le_mul_right e hpow
      have hlow : 4*2^(t+1)*f≥6*J+16 := by
        have h4 := congrArg (fun n : Nat => 4*n) he
        rw [Nat.mul_add,Nat.mul_assoc] at h4
        omega
      have hpoweq : 4*2^(t+1)*f=8*2^t*f := by
        rw [Nat.pow_succ,show (8:Nat)=4*2 by decide]; ac_rfl
      rw [hpoweq] at hlow
      have hmul := Nat.mul_le_mul_left (3^(t+1)) hlow
      have hmul' : 3^(t+1)*(6*J+16)≤8*2^t*v := by
        rw [hres]
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul
      have hcap : v≤(2*J+5)+2*t+4 := by omega
      have hratio := Nat.le_trans (Nat.mul_le_mul_left (8*2^t) hcap)
        (shifted_ratio (2*J+5) t 4 (by omega) (by omega))
      have hstrict : 9*(2*J+5)<3*(6*J+16) := by omega
      have hbad := Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide : 0<3) : 0<3^t)
      rw [Nat.pow_succ] at hmul'
      have hbad' : 9*3^t*(2*J+5)<3^t*3*(6*J+16) := by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hbad
      omega
  rcases (show m=0 ∨ m=1 by omega) with h | h
  · right
    refine ⟨h,?_⟩
    by_cases ht : t=0
    · rw [h] at hlo
      rw [ht] at he hres
      simp at hlo he hres
      omega
    · omega
  · left
    refine ⟨h,?_⟩
    by_cases ht : t=0
    · exact ht
    · let q := t-1
      have hq : t=q+1 := by dsimp [q]; omega
      rw [h] at hhi
      simp at hhi
      have hlow : J+3≤2^(t+1)*f := by omega
      have hp : 2^(t+1)=4*2^q := by
        rw [hq,show q+1+1=q+2 by omega,Nat.pow_add]; simp [Nat.mul_comm]
      have hp3 : 3^(t+1)=9*3^q := by
        rw [hq,show q+1+1=q+2 by omega,Nat.pow_add]; simp [Nat.mul_comm]
      rw [hp] at hlow
      rw [hp3] at hres
      have hmul := Nat.mul_le_mul_left (2*(9*3^q)) hlow
      have hmul' : 18*3^q*(J+3)≤8*2^q*v := by
        rw [hres]
        rw [show (18:Nat)=2*9 by decide,show (8:Nat)=2*4 by decide]
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul
      have hcap : v≤(2*J+5)+2*q+6 := by omega
      have hratio := Nat.le_trans (Nat.mul_le_mul_left (8*2^q) hcap)
        (shifted_ratio (2*J+5) q 6 (by omega) (by omega))
      have hstrict : 9*(2*J+5)<18*(J+3) := by omega
      have hbad := Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide : 0<3) : 0<3^q)
      have hbad' : 9*3^q*(2*J+5)<18*3^q*(J+3) := by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hbad
      omega

/-- Source classification of a cheap gap with exactly one odd exit. -/
theorem source_even_parent_one_odd_resonance
    (j a entry h u m z v r : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (htail : SameLevelPath (firstFailIndex u) u z r)
    (hz : bitOutcome z=some v) (hv : firstFailIndex v=firstFailIndex u+1)
    (hlast : (z+firstFailIndex z)%2=0)
    (hcheap : (j+3)^2*((max (3*(j+3)^2) (6*(2*firstFailIndex u+5))+
      (2*firstFailIndex u+5))*(2*(2*firstFailIndex u+5)+1))<2^(j+1)) :
    ((m=1 ∧ oddExitValuation h=0 ∧ (j+1)%3=1) ∨
     (m=0 ∧ 0<oddExitValuation h)) ∧
      3^(oddExitValuation h+1)∣2*firstFailIndex u+5 := by
  obtain ⟨delta,D,P,t,d,htExact,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data_exact j a entry h u m ha hae heven hentry hpath ho hodd
  obtain ⟨prec,b,C,f,e,hprec,hbp,hb3,hbU,hQ,ht,hQlower,hx',hprecEq,hC,hbEq,hdelta,hc,he,hf⟩ :=
    even_parent_exact_decomposition_with_budget (j+1) delta m D P t d hj
      (by omega) hhi hD hDodd hP hfactor
  let L := firstFailIndex u
  let U := max (3*(j+3)^2) (6*(2*L+5))
  let V := 2*L+5
  have h0 : 2*u+5=2^prec*C+b := hx.trans hx'
  have hbU' : b≤U := by
    change b≤max (3*(j+3)^2) (6*(2*L+5))
    exact Nat.le_trans (by simpa [show j+1+2=j+3 by omega] using hbU)
      (Nat.le_max_left _ _)
  rw [show j+1+2=j+3 by omega] at hQlower
  have hgap : (U+V)*(2*V+1)<2^prec := by
    change (j+3)^2*((U+V)*(2*V+1))<2^(j+1) at hcheap
    by_cases hh : 2^prec≤(U+V)*(2*V+1)
    · have hmul := Nat.mul_le_mul_left ((j+3)^2) hh
      omega
    · omega
  have hsize : (b+V)*(2*V+1)<2^prec :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : b+V≤U+V)) hgap
  obtain ⟨q,hqlo,hqhi,_,heven⟩ := source_ternary_even_exit_deficit_band u z v r htail hz hlast hv
  change V<q at hqlo
  change q≤2*V at hqhi
  change (2*u+5)+2^(r+1)*q=2^(L+4)+V at heven
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 (show prec≤L+4 by omega)
  rw [h0,hY] at heven
  have hres := dyadic_even_return_resonance prec (r+1) b V q C Y
    hbp (by dsimp [V]; omega) hqlo hqhi hsize heven
  have hkh := same_level_path_last (j+1) entry h m hpath
  have hodd' : (h+firstFailIndex h)%2=1 := by simpa only [hkh] using hodd
  have hcap := source_odd_address_cap h u ho hodd'
  have htEq : oddExitValuation h=t := by
    dsimp [oddExitValuation]
    rw [hkh]
    exact htExact.symm
  rw [hkh,htEq] at hcap
  have hcase := one_odd_resonance_parameters (j+1) m t e f V hj
    (by omega) (by omega) hc (by dsimp [V,L]; omega)
    (by dsimp [V,L]; omega) (hres.symm.trans hbEq)
  have hdiv : 3^(t+1)∣V := ⟨f,hres.symm.trans hbEq⟩
  rw [htEq]
  refine ⟨?_,hdiv⟩
  rcases hcase with ⟨hm,ht0⟩ | ⟨hm,htpos⟩
  · left
    have hu := source_odd_zero_valuation_address h u ho hodd' (htEq.trans ht0)
    rw [hkh] at hu
    rw [ht0] at hdiv
    simp at hdiv
    change 3∣2*firstFailIndex u+5 at hdiv
    omega
  · exact Or.inr ⟨hm,htpos⟩

#print axioms one_odd_resonance_parameters
#print axioms source_even_parent_one_odd_resonance

end CascadeFastReturn
