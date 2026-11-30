import EvenReturnBudget

namespace CascadeFastReturn
open CascadeBitSweep
open Agent7EvenParentFatal

private theorem power_ratio (v t : Nat) (hv : 32≤v) :
    8*2^t*(v+2*t+4)≤9*3^t*v := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    have hlin : 2*(v+2*(t+1)+4)≤3*(v+2*t+4) := by omega
    calc
      8*2^(t+1)*(v+2*(t+1)+4) = (8*2^t)*(2*(v+2*(t+1)+4)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (8*2^t)*(3*(v+2*t+4)) := Nat.mul_le_mul_left _ hlin
      _ = 3*(8*2^t*(v+2*t+4)) := by ac_rfl
      _ ≤ 3*(9*3^t*v) := Nat.mul_le_mul_left _ ih
      _ = 9*3^(t+1)*v := by rw [Nat.pow_succ]; ac_rfl

/-- One positive-residue numerator update reaches two thirds of the new seam.
Two successive updates overshoot the seam, without any valuation/depth bound. -/
theorem odd_numerator_seam_growth (v u t m A B : Nat)
    (hv : 32≤v) (hu : u≤v+2*t+4) (hA : 0<A) :
    let P := 3^(t+1)*(B+A*(2^(m+1)-1)*v)
    let A' := A*2^(m+t+2)
    3*P≥2*A'*u ∧ (3*B≥2*A*v → P>A'*u) := by
  let M := 2^m
  let T := 2^t
  let S := 3^t
  have hM : 1≤M := Nat.one_le_pow _ _ (by decide)
  have hS : 0<S := Nat.pow_pos (by decide)
  have hratio : 8*T*u≤9*S*v := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (power_ratio v t hv)
  have hm : 2^(m+1)=2*M := by rw [Nat.pow_succ]; dsimp [M]; omega
  have hp : 2^(m+t+2)=4*M*T := by
    rw [show m+t+2=2+m+t by omega,Nat.pow_add,Nat.pow_add]
  let Q := B+A*(2*M-1)*v
  have hQ : A*M*v≤Q := by
    have hmul := Nat.mul_le_mul_right v (Nat.mul_le_mul_left A (show M≤2*M-1 by omega))
    dsimp [Q]; omega
  have hr1 := Nat.mul_le_mul_left (9*S) hQ
  have hr2 := Nat.mul_le_mul_left (A*M) hratio
  have hfirst : 8*A*M*T*u≤9*S*Q := by
    calc
      _ = (A*M)*(8*T*u) := by ac_rfl
      _ ≤ (A*M)*(9*S*v) := hr2
      _ = (9*S)*(A*M*v) := by ac_rfl
      _ ≤ _ := hr1
  constructor
  · change 2*(A*2^(m+t+2))*u≤3*(3^(t+1)*(B+A*(2^(m+1)-1)*v))
    rw [hm,hp,Nat.pow_succ]
    change 2*(A*(4*M*T))*u≤3*((S*3)*Q)
    calc
      _ = 8*A*M*T*u := by ac_rfl
      _ ≤ 9*S*Q := hfirst
      _ = _ := by ac_rfl
  · intro hb
    have hmul : 3*Q≥5*A*M*v := by
      have hsplit : A*(2*M-1)*v+A*v=2*(A*M*v) := by
        calc
          _ = A*((2*M-1)+1)*v := by rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
          _ = _ := by rw [show (2*M-1)+1=2*M by omega]; ac_rfl
      have h3Q : 3*Q=3*B+3*(A*(2*M-1)*v) := by dsimp [Q]; rw [Nat.mul_add]
      have hb' : 2*(A*v)≤3*B := by simpa only [Nat.mul_assoc] using hb
      have hAm : A*v≤A*M*v := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_right v (Nat.mul_le_mul_left A hM)
      have hmul' : 5*(A*M*v)≤3*Q := by omega
      simpa only [Nat.mul_assoc] using hmul'
    have hpos : 0<S*v := Nat.mul_pos hS (by omega)
    have hr' : 8*(T*u)≤9*(S*v) := by simpa only [Nat.mul_assoc] using hratio
    have hs' : 4*(T*u)<5*(S*v) := by omega
    have hstrict : 4*T*u<5*S*v := by simpa only [Nat.mul_assoc] using hs'
    have hproduct := Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos hA (by omega : 0<M))
    have hbound := Nat.mul_le_mul_left S hmul
    change A*2^(m+t+2)*u < 3^(t+1)*(B+A*(2^(m+1)-1)*v)
    rw [hm,hp,Nat.pow_succ]
    change A*(4*M*T)*u<(S*3)*Q
    calc
      _ = (A*M)*(4*T*u) := by ac_rfl
      _ < (A*M)*(5*S*v) := hproduct
      _ = S*(5*A*M*v) := by ac_rfl
      _ ≤ S*(3*Q) := hbound
      _ = _ := by ac_rfl

/-- The exact numerator is unique when its size is below the original precision. -/
theorem positive_numerator_unique (a C D B E : Nat)
    (hb : B<2^a) (he : E<2^a)
    (h : 2^a*C+B=2^a*D+E) : B=E := by
  have hm := congrArg (fun z : Nat => z%(2^a)) h
  simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt he] using hm

/-- A normalized even-return resonance is impossible if an exact positive
numerator already exceeds the seam and still fits inside the precision. -/
theorem excess_numerator_no_even (a H k x C B q n : Nat)
    (hH : H≤a) (ha : a≤k+4)
    (hb : 2^H*(2*k+5)<B) (hB : B<2^a)
    (hsize : (B+2^H*(2*k+5))*(2*(2*k+5)+1)<2^a)
    (hdec : 2^H*x=2^a*C+B)
    (hqlo : 2*k+5<q) (hqhi : q≤2*(2*k+5))
    (heq : x+2^n*q=2^(k+4)+(2*k+5)) : False := by
  have hpow : 2^a=2^H*2^(a-H) := by
    rw [←Nat.pow_add,show H+(a-H)=a by omega]
  have hd1 : 2^H∣2^a*C := by
    refine ⟨2^(a-H)*C,?_⟩
    rw [hpow,Nat.mul_assoc]
  obtain ⟨b,hb'⟩ := (Nat.dvd_add_iff_right hd1).2 (show 2^H∣2^a*C+B from ⟨x,hdec.symm⟩)
  have hxs : x=2^(a-H)*C+b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    rw [hdec,hpow,hb',Nat.mul_add,Nat.mul_assoc]
  have hv : 2*k+5<b := by
    by_cases ht : b≤2*k+5
    · have hle := Nat.mul_le_mul_left (2^H) ht
      omega
    · omega
  have hsize' : (b+(2*k+5))*(2*(2*k+5)+1)<2^(a-H) := by
    have hs : 2^H*((b+(2*k+5))*(2*(2*k+5)+1))<2^H*2^(a-H) := by
      rw [←hpow,←Nat.mul_assoc,Nat.mul_add (2^H) b (2*k+5),←hb']
      exact hsize
    by_cases ht : 2^(a-H)≤(b+(2*k+5))*(2*(2*k+5)+1)
    · have hle := Nat.mul_le_mul_left (2^H) ht
      omega
    · omega
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 (show a-H≤k+4 by omega)
  rw [hxs,hY] at heq
  have hres := dyadic_even_return_resonance (a-H) n b (2*k+5) q C Y
    (by omega) (by omega) hqlo hqhi hsize' heq
  omega

private theorem numerator_contraction (m U v q : Nat) (hU : 6*v≤U)
    (hq : q≤2^(m+1)) : 3*(U+q*v)≤2^(m+2)*U := by
  have hm : 1≤2^m := Nat.one_le_pow m 2 (by decide)
  have hp : 2^(m+1)=2*2^m := by rw [Nat.pow_succ]; omega
  have hp2 : 2^(m+2)=4*2^m := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hqv := Nat.mul_le_mul_right v hq
  rw [hp] at hqv
  have hscale : 3*((2*2^m)*v)=2^m*(6*v) := by
    rw [show (6:Nat)=3*2 by decide]
    ac_rfl
  have hqv3 := Nat.mul_le_mul_left 3 hqv
  rw [hscale] at hqv3
  have hb := Nat.mul_le_mul_left (2^m) hU
  have hUle := Nat.mul_le_mul_right U hm
  simp only [Nat.one_mul] at hUle
  rw [Nat.mul_add,hp2, Nat.mul_assoc]
  omega

/-- Exact recursive numerator and its size bound, with an arbitrary
already-compressed prefix. -/
theorem odd_numerator_step (a v k x y H W m t C0 B0 U : Nat)
    (hk : a≤k+4) (hv : 2*k+5≤v)
    (hdec : 2^H*x=2^a*C0+B0) (hBbound : B0≤W*U) (hW : 2^H≤W)
    (hvU : 6*v≤U)
    (heq : 2^(m+t+2)*y=3^(t+1)*(x+(2^(m+1)-1)*(2^(k+4)+(2*k+5)))) :
    let B1 := 3^(t+1)*(B0+2^H*(2^(m+1)-1)*(2*k+5))
    ∃ C1, 2^(H+(m+t+2))*y=2^a*C1+B1 ∧
      B1≤(W*(2^(m+2)*3^t))*U ∧ 2^(H+(m+t+2))≤W*(2^(m+2)*3^t) := by
  let q := 2^(m+1)-1
  let C1 := 3^(t+1)*(C0+2^H*q*2^(k+4-a))
  let B1 := 3^(t+1)*(B0+2^H*q*(2*k+5))
  have hpow : 2^(k+4)=2^a*2^(k+4-a) := by
    rw [←Nat.pow_add,show a+(k+4-a)=k+4 by omega]
  have hterm : 2^(H+(m+t+2))*y =
      3^(t+1)*(2^H*x+2^H*q*2^(k+4)+2^H*q*(2*k+5)) := by
    rw [Nat.pow_add,Nat.mul_assoc,heq]
    change 2^H*(3^(t+1)*(x+q*(2^(k+4)+(2*k+5))))=_
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have hnew : 2^(H+(m+t+2))*y=2^a*C1+B1 := by
    rw [hterm,hdec,hpow]
    dsimp [C1,B1]
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl
  have hq : q≤2^(m+1) := Nat.sub_le _ _
  have hcon := numerator_contraction m U v q hvU hq
  have hs : 2^H*q*(2*k+5)≤W*(q*v) := by
    calc
      2^H*q*(2*k+5) ≤ (W*q)*v := Nat.mul_le_mul (Nat.mul_le_mul_right q hW) hv
      _ = W*(q*v) := by ac_rfl
  have hsum : B0+2^H*q*(2*k+5)≤W*(U+q*v) := by
    rw [Nat.mul_add W U (q*v)]
    exact Nat.add_le_add hBbound hs
  have hB1bound : B1≤(W*(2^(m+2)*3^t))*U := by
    calc
      B1 ≤ 3^(t+1)*(W*(U+q*v)) := Nat.mul_le_mul_left _ hsum
      _ = (W*3^t)*(3*(U+q*v)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (W*3^t)*(2^(m+2)*U) := Nat.mul_le_mul_left _ hcon
      _ = (W*(2^(m+2)*3^t))*U := by ac_rfl
  have ht : 2^t≤3^t := Nat.pow_le_pow_left (by decide) t
  have hfactor : 2^(m+t+2)=2^(m+2)*2^t := by
    rw [←Nat.pow_add,show m+2+t=m+t+2 by omega]
  have hW1 : 2^(H+(m+t+2))≤W*(2^(m+2)*3^t) := by
    rw [Nat.pow_add,hfactor]
    exact Nat.mul_le_mul hW (Nat.mul_le_mul_left _ ht)
  exact ⟨C1,hnew,hB1bound,hW1⟩

/-- A streak with at least two extra genuine odd exits cannot return even
under the strict budget; the final even-reset depth is uncharged. -/
theorem source_two_more_odd_even_budget
    (start p h1 u1 m1 h2 u2 m2 H W a C b U z v r : Nat)
    (hJ : 32≤firstFailIndex start) (ha : a≤firstFailIndex start+4)
    (h0 : 2*start+5=2^a*C+b) (hb : 0<b) (hb3 : 3∣b) (hbU : b≤U)
    (hvU : 6*(2*firstFailIndex u2+5)≤U)
    (hs : SourceOddStreak start p H W)
    (hp1 : SameLevelPath (firstFailIndex p) p h1 m1)
    (ho1 : bitOutcome h1=some u1) (hodd1 : (h1+firstFailIndex h1)%2=1)
    (hp2 : SameLevelPath (firstFailIndex u1) u1 h2 m2)
    (ho2 : bitOutcome h2=some u2) (hodd2 : (h2+firstFailIndex h2)%2=1)
    (htail : SameLevelPath (firstFailIndex u2) u2 z r)
    (hz : bitOutcome z=some v) (hv : firstFailIndex v=firstFailIndex u2+1)
    (hlast : (z+firstFailIndex z)%2=0) :
    let W1 := W*(2^(m1+2)*3^(oddExitValuation h1))
    let W2 := W1*(2^(m2+2)*3^(oddExitValuation h2))
    let L := firstFailIndex u2
    2^a≤W2*((U+(2*L+5))*(2*(2*L+5)+1)) := by
  let k0 := firstFailIndex p
  let k1 := firstFailIndex u1
  let k2 := firstFailIndex u2
  let t1 := oddExitValuation h1
  let t2 := oddExitValuation h2
  let H1 := H+(m1+t1+2)
  let H2 := H1+(m2+t2+2)
  let W1 := W*(2^(m1+2)*3^t1)
  let W2 := W1*(2^(m2+2)*3^t2)
  let V := 2*k2+5
  have hm := source_odd_streak_level_mono hs
  have hkh1 := same_level_path_last k0 p h1 m1 hp1
  have hkh2 := same_level_path_last k1 u1 h2 m2 hp2
  have hg1 := bitOutcome_odd_address_increases h1 u1 ho1 hodd1
  have hg2 := bitOutcome_odd_address_increases h2 u2 ho2 hodd2
  have hc1 := source_odd_address_cap h1 u1 ho1 hodd1
  have hc2 := source_odd_address_cap h2 u2 ho2 hodd2
  change firstFailIndex h1=k0 at hkh1
  change firstFailIndex h2=k1 at hkh2
  change firstFailIndex start≤k0 at hm
  change firstFailIndex h1<k1 at hg1
  change firstFailIndex h2<k2 at hg2
  change k1≤firstFailIndex h1+t1+2 at hc1
  change k2≤firstFailIndex h2+t2+2 at hc2
  have h01 : k0<k1 := by omega
  have h12 : k1<k2 := by omega
  have hcap1 : k1≤k0+t1+2 := by omega
  have hcap2 : k2≤k1+t2+2 := by omega
  have chain := source_odd_streak_budget_chain (a:=a) (L:=k2) hs ha (by omega)
  obtain ⟨C0,B0,hdec,hBpos,hB3,hBbound,hW⟩ :=
    odd_budget_chain_decompose chain C b U h0 hb hb3 hbU hvU
  have eq1 := odd_level_exit_scaled_eq p h1 u1 m1 hp1 ho1 hodd1
  have eq2 := odd_level_exit_scaled_eq u1 h2 u2 m2 hp2 ho2 hodd2
  let B1 := 3^(t1+1)*(B0+2^H*(2^(m1+1)-1)*(2*k0+5))
  let B2 := 3^(t2+1)*(B1+2^H1*(2^(m2+1)-1)*(2*k1+5))
  obtain ⟨C1,hd1,hB1,hW1⟩ := odd_numerator_step a V k0 (2*p+5) (2*u1+5)
    H W m1 t1 C0 B0 U (by omega) (by dsimp [V]; omega) hdec hBbound hW hvU eq1
  change 2^H1*(2*u1+5)=2^a*C1+B1 at hd1
  change B1≤W1*U at hB1
  change 2^H1≤W1 at hW1
  obtain ⟨C2,hd2,hB2,hW2⟩ := odd_numerator_step a V k1 (2*u1+5) (2*u2+5)
    H1 W1 m2 t2 C1 B1 U (by omega) (by dsimp [V]; omega) hd1 hB1 hW1 hvU eq2
  change 2^H2*(2*u2+5)=2^a*C2+B2 at hd2
  change B2≤W2*U at hB2
  change 2^H2≤W2 at hW2
  have hlow := (odd_numerator_seam_growth (2*k0+5) (2*k1+5) t1 m1 (2^H) B0
    (by omega) (by omega) (Nat.pow_pos (by decide))).1
  have hh1 : 2^H1=2^H*2^(m1+t1+2) := by dsimp [H1]; rw [Nat.pow_add]
  have hh2 : 2^H2=2^H1*2^(m2+t2+2) := by dsimp [H2]; rw [Nat.pow_add]
  have hlow' : 3*B1≥2*2^H1*(2*k1+5) := by
    rw [hh1]
    simpa only [B1,Nat.mul_assoc] using hlow
  have hhigh := (odd_numerator_seam_growth (2*k1+5) (2*k2+5) t2 m2 (2^H1) B1
    (by omega) (by omega) (Nat.pow_pos (by decide))).2 hlow'
  have hhigh' : 2^H2*V<B2 := by
    rw [hh2]
    exact hhigh
  change 2^a≤W2*((U+V)*(2*V+1))
  by_cases hgap : W2*((U+V)*(2*V+1))<2^a
  · have hV : 0<V := by dsimp [V]; omega
    have hWle : W2≤W2*((U+V)*(2*V+1)) := by
      have h := Nat.mul_le_mul_left W2 (show 1≤(U+V)*(2*V+1) from Nat.mul_pos (by omega) (by omega))
      simpa only [Nat.mul_one] using h
    have hH : H2≤a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 (by omega)
    have hsum : B2+2^H2*V≤W2*(U+V) := by
      rw [Nat.mul_add W2 U V]
      exact Nat.add_le_add hB2 (Nat.mul_le_mul_right V hW2)
    have hsize : (B2+2^H2*V)*(2*V+1)<2^a := by
      have h := Nat.mul_le_mul_right (2*V+1) hsum
      rw [Nat.mul_assoc] at h
      omega
    have hBlt : B2<2^a := by
      have h := Nat.mul_le_mul_left (B2+2^H2*V) (show 1≤2*V+1 by omega)
      rw [Nat.mul_one] at h
      omega
    obtain ⟨q,hqlo,hqhi,_,heq⟩ := source_ternary_even_exit_deficit_band u2 z v r htail hz hlast hv
    exact False.elim (excess_numerator_no_even a H2 k2 (2*u2+5) C2 B2 q (r+1)
      hH (by omega) hhigh' hBlt hsize hd2 hqlo hqhi heq)
  · omega

/-- Actual even-parent entrance: three or more successful odd exits force
the full preceding mixed-cost budget before the next successful even exit. -/
theorem source_even_parent_long_odd_return_budget
    (j a entry h u m p h1 u1 m1 h2 u2 m2 H W z v r : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceOddStreak u p H W)
    (hp1 : SameLevelPath (firstFailIndex p) p h1 m1)
    (ho1 : bitOutcome h1=some u1) (hodd1 : (h1+firstFailIndex h1)%2=1)
    (hp2 : SameLevelPath (firstFailIndex u1) u1 h2 m2)
    (ho2 : bitOutcome h2=some u2) (hodd2 : (h2+firstFailIndex h2)%2=1)
    (htail : SameLevelPath (firstFailIndex u2) u2 z r)
    (hz : bitOutcome z=some v) (hv : firstFailIndex v=firstFailIndex u2+1)
    (hlast : (z+firstFailIndex z)%2=0) :
    let W1 := W*(2^(m1+2)*3^(oddExitValuation h1))
    let W2 := W1*(2^(m2+2)*3^(oddExitValuation h2))
    let L := firstFailIndex u2
    let U := max (3*(j+3)^2) (6*(2*L+5))
    2^(j+1)≤(j+3)^2*(W2*((U+(2*L+5))*(2*(2*L+5)+1))) := by
  obtain ⟨delta,D,P,t,d,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data j a entry h u m ha hae heven hentry hpath ho hodd
  obtain ⟨prec,b,C,hprec,hbp,hb3,hbU,hQ,ht,hQlower,hx'⟩ :=
    even_parent_decomposition_with_budget (j+1) delta m D P t d hj
      (by omega) hhi hD hDodd hP hfactor
  let L := firstFailIndex u2
  let U := max (3*(j+3)^2) (6*(2*L+5))
  have h0 : 2*u+5=2^prec*C+b := hx.trans hx'
  have hbU' : b≤U := by
    change b≤max (3*(j+3)^2) (6*(2*L+5))
    exact Nat.le_trans (by simpa [show j+1+2=j+3 by omega] using hbU)
      (Nat.le_max_left _ _)
  have hvU : 6*(2*L+5)≤U := Nat.le_max_right _ _
  have hbound := source_two_more_odd_even_budget u p h1 u1 m1 h2 u2 m2 H W prec C b U z v r
    (by omega) (by omega) h0 hbp hb3 hbU' hvU hs hp1 ho1 hodd1 hp2 ho2 hodd2 htail hz hv hlast
  rw [show j+1+2=j+3 by omega] at hQlower
  exact Nat.le_trans hQlower (Nat.mul_le_mul_left ((j+3)^2) hbound)

#print axioms source_even_parent_long_odd_return_budget
#print axioms odd_numerator_step
#print axioms source_two_more_odd_even_budget
#print axioms odd_numerator_seam_growth
#print axioms positive_numerator_unique
#print axioms excess_numerator_no_even
end CascadeFastReturn
