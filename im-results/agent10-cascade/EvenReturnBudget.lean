import TernarySuffixSource

namespace CascadeFastReturn
open CascadeBitSweep
open Agent7EvenParentFatal

/-- Exact resonance necessary for any narrow successful even return. -/
theorem dyadic_even_return_resonance (a w b v q C Y : Nat)
    (hb : 0 < b) (hv : 0 < v) (hqlo : v < q) (hqhi : q ≤ 2*v)
    (hsize : (b+v)*(2*v+1) < 2^a)
    (heq : 2^a*C+b+2^w*q = 2^a*Y+v) : b = v := by
  have hsmall : b+v < 2^a := by
    have hmul := Nat.mul_le_mul_left (b+v) (show 1 ≤ 2*v+1 by omega)
    simp only [Nat.mul_one] at hmul
    omega
  have hmod (M : Nat) (hM : M ∣ 2^a) :
      (b+2^w*q)%M = v%M := by
    obtain ⟨k,hk⟩ := hM
    have he : M*(k*C)+(b+2^w*q) = M*(k*Y)+v := by
      rw [hk] at heq
      simpa only [Nat.mul_assoc, Nat.add_assoc] using heq
    simpa only [Nat.mul_add_mod_self_left] using
      congrArg (fun z : Nat => z%M) he
  have hlarge (M : Nat) (hM : M ∣ 2^a) (hW : M ∣ 2^w)
      (hMb : b < M) (hMv : v < M) : b = v := by
    obtain ⟨k,hk⟩ := hW
    have he := hmod M hM
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hMb, Nat.mod_eq_of_lt hMv] at he
    exact he
  by_cases hwa : a ≤ w
  · exact hlarge (2^a) (Nat.dvd_refl _) (Nat.pow_dvd_pow 2 hwa)
      (by omega) (by omega)
  · by_cases hsame : b = v
    · exact hsame
    · have h2 : 2^w ≤ b+v := by
        by_cases hle : 2^w ≤ b+v
        · exact hle
        · exact False.elim (hsame (hlarge (2^w)
            (Nat.pow_dvd_pow 2 (by omega : w≤a)) (Nat.dvd_refl _)
            (by omega) (by omega)))
      have hmul := Nat.mul_le_mul h2 hqhi
      have hprod : (b+v)*(2*v+1) = (b+v)*(2*v)+(b+v) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hsum : b+2^w*q < 2^a := by omega
      have he := hmod (2^a) (Nat.dvd_refl _)
      rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (by omega : v < 2^a)] at he
      have hp : 0 < 2^w := Nat.pow_pos (by decide)
      have hvle := Nat.mul_le_mul_right q (show 1 ≤ 2^w by omega)
      simp only [Nat.one_mul] at hvle
      omega

/-- Positive residue with the exact remaining precision and stronger gap. -/
theorem odd_budget_chain_exact_residue {a v x0 x H W : Nat}
    (hc : OddBudgetChain a v x0 x H W)
    (C b U : Nat) (h0 : x0=2^a*C+b) (hb : 0<b)
    (hb3 : 3∣b) (hU : b≤U) (hvU : 6*v≤U)
    (hgap : W*((U+v)*(2*v+1))<2^a) :
    ∃ C' b', H≤a ∧ x=2^(a-H)*C'+b' ∧ 0<b' ∧
      3∣b' ∧ (b'+v)*(2*v+1)<2^(a-H) := by
  obtain ⟨C0,B,hdec,hBpos,hB3,hBbound,hW⟩ :=
    odd_budget_chain_decompose hc C b U h0 hb hb3 hU hvU
  have hUpos : 0<U := by omega
  have hprod : 1≤(U+v)*(2*v+1) := Nat.mul_pos (by omega) (by omega)
  have hWle := Nat.mul_le_mul_left W hprod
  simp only [Nat.mul_one] at hWle
  have hH : H≤a := by
    have hp : 2^H≤2^a := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 hp
  let a' := a-H
  have hpow : 2^a=2^H*2^a' := by
    rw [←Nat.pow_add,show H+a'=a by dsimp [a']; omega]
  have hd1 : 2^H∣2^a*C0 := by
    refine ⟨2^a'*C0,?_⟩
    rw [hpow,Nat.mul_assoc]
  have hd2 : 2^H∣2^a*C0+B := ⟨x,hdec.symm⟩
  obtain ⟨b',hB⟩ := (Nat.dvd_add_iff_right hd1).2 hd2
  have hxmul : 2^H*x=2^H*(2^a'*C0+b') := by
    rw [hdec,hpow,hB,Nat.mul_add,Nat.mul_assoc]
  have hx : x=2^a'*C0+b' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hxmul
  have hbpos : 0<b' := by
    by_cases hz : b'=0
    · simp [hz] at hB
      omega
    · omega
  have hb3' : 3∣b' := by
    have hmod := Nat.mod_eq_zero_of_dvd hB3
    rw [hB,Nat.mul_mod] at hmod
    have hn := pow2_not_divisible_three H
    have hlt := Nat.mod_lt (2^H) (by decide : 0<3)
    have hr := Nat.mod_lt b' (by decide : 0<3)
    have hh : 2^H%3=1 ∨ 2^H%3=2 := by omega
    rcases hh with hh | hh
    · rw [hh,Nat.one_mul,Nat.mod_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    · rw [hh] at hmod
      exact Nat.dvd_of_mod_eq_zero (by omega)
  have hbV : 2^H*(b'+v)≤W*(U+v) := by
    rw [Nat.mul_add,Nat.mul_add,←hB]
    have hvle := Nat.mul_le_mul_right v hW
    omega
  have hscale := Nat.mul_le_mul_right (2*v+1) hbV
  rw [Nat.mul_assoc,Nat.mul_assoc] at hscale
  have hbig : 2^H*((b'+v)*(2*v+1))<2^H*2^a' := by
    rw [←hpow]
    omega
  have hsize : (b'+v)*(2*v+1)<2^a' := by
    by_cases h : 2^a'≤(b'+v)*(2*v+1)
    · have hbad := Nat.mul_le_mul_left (2^H) h
      omega
    · omega
  exact ⟨C0,b',hH,hx,hbpos,hb3',hsize⟩

/-- A cheap odd streak between successful even exits forces resonance and linear total precision loss. -/
theorem source_odd_streak_even_return_budget (j a entry h u m endH H W z v r : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceOddStreak u endH H W)
    (htail : SameLevelPath (firstFailIndex endH) endH z r)
    (hz : bitOutcome z=some v)
    (hv : firstFailIndex v=firstFailIndex endH+1) (hlast : (z+firstFailIndex z)%2=0)
    (hcheap : (j+3)^2*(W*((max (3*(j+3)^2) (6*(2*firstFailIndex endH+5))+
       (2*firstFailIndex endH+5))*(2*(2*firstFailIndex endH+5)+1)))<2^(j+1)) :
    let L := firstFailIndex endH
    3∣2*L+5 ∧ 2^(j+1)≤(j+3)^2*(2^(H+(r+1))*(2*(2*L+5))) := by
  obtain ⟨delta,D,P,t,d,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data j a entry h u m ha hae heven hentry hpath ho hodd
  obtain ⟨prec,b,C,hprec,hbp,hb3,hbU,hQ,ht,hQlower,hx'⟩ :=
    even_parent_decomposition_with_budget (j+1) delta m D P t d hj
      (by omega) hhi hD hDodd hP hfactor
  let L := firstFailIndex endH
  let U := max (3*(j+3)^2) (6*(2*L+5))
  have hm := source_odd_streak_level_mono hs
  have chain := source_odd_streak_budget_chain (a:=prec) (L:=L) hs (by omega) (Nat.le_refl _)
  have h0 : 2*u+5=2^prec*C+b := hx.trans hx'
  have hbU' : b≤U := by
    change b≤max (3*(j+3)^2) (6*(2*L+5))
    exact Nat.le_trans (by simpa [show j+1+2=j+3 by omega] using hbU)
      (Nat.le_max_left _ _)
  have hvU : 6*(2*L+5)≤U := Nat.le_max_right _ _
  rw [show j+1+2=j+3 by omega] at hQlower
  have hgap : W*((U+(2*L+5))*(2*(2*L+5)+1))<2^prec := by
    change (j+3)^2*(W*((U+(2*L+5))*(2*(2*L+5)+1)))<2^(j+1) at hcheap
    by_cases h : 2^prec≤W*((U+(2*L+5))*(2*(2*L+5)+1))
    · have hm := Nat.mul_le_mul_left ((j+3)^2) h
      omega
    · omega
  obtain ⟨C',b',hH,hdec,hbp',hb3',hs'⟩ :=
    odd_budget_chain_exact_residue chain C b U h0 hbp hb3 hbU' hvU hgap
  obtain ⟨q,hqlo,hqhi,_,heq⟩ := source_ternary_even_exit_deficit_band endH z v r htail hz hlast hv
  change 2*L+5<q at hqlo
  change q≤2*(2*L+5) at hqhi
  change (2*endH+5)+2^(r+1)*q=2^(L+4)+(2*L+5) at heq
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 (show prec-H≤L+4 by omega)
  rw [hdec,hY] at heq
  have hres := dyadic_even_return_resonance (prec-H) (r+1) b' (2*L+5) q C' Y
    hbp' (by omega) hqlo hqhi hs' heq
  have hdiv : 2^(prec-H)∣2^(r+1)*q := by
    rw [hres] at heq
    have hs : 2^(prec-H)*C'+2^(r+1)*q=2^(prec-H)*Y := by omega
    have hd : 2^(prec-H)∣2^(prec-H)*C' := ⟨C',rfl⟩
    exact (Nat.dvd_add_iff_right hd).2 ⟨Y,hs.symm⟩
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by decide)) (show 0<q by omega)) hdiv
  have hpow : 2^prec=2^H*2^(prec-H) := by
    rw [←Nat.pow_add,show H+(prec-H)=prec by omega]
  have hbnd : 2^prec≤2^(H+(r+1))*(2*(2*L+5)) := by
    rw [hpow,Nat.pow_add (a:=2) H (r+1),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hle (Nat.mul_le_mul_left _ hqhi))
  exact ⟨hres ▸ hb3',Nat.le_trans hQlower (Nat.mul_le_mul_left _ hbnd)⟩

#print axioms dyadic_even_return_resonance
#print axioms odd_budget_chain_exact_residue
#print axioms source_odd_streak_even_return_budget
end CascadeFastReturn
