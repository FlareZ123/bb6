import H215CriticalScan
namespace H215
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] run

/-- Each shrinking link increases total alternating mass, and imposes the
    stronger separator inequality needed for future critical entry. -/
theorem double_even_strong_balance {s t : DoubleParams} (h : DoubleEvenLink s t) :
    3*t.j≤2*t.k := by
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  omega

theorem double_chain_strong_balance {n : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain n s t) (hb : 3*s.j≤2*s.k) : 3*t.j≤2*t.k := by
  induction h with
  | nil s => exact hb
  | cons h₁ h₂ ih => exact ih (double_even_strong_balance h₁)

theorem double_chain_total_mass {n : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain n s t) :
    doubleOuterMass s+2*s.b+n≤doubleOuterMass t+2*t.b := by
  have hm := double_chain_outer_mass h
  have hi := double_chain_inner h
  omega

theorem nested_double_quantitative_exit (a eps t : Nat) (ha : a%2=0) (ha' : 4≤a)
    (hat : a≤t) (he : eps≤1) :
    ∃ (steps : Nat) (s : DoubleParams), 0<steps ∧ run steps
      (B1 (P (3*a) (ZZ (Ones (4+eps) (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank))) =
      some (doubleSection s.k s.j s.b (3*t+1) s.rho 0) ∧
      7≤s.k ∧ 5*t+6≤s.b ∧ 3*s.j≤2*s.k ∧ s.rho≤1 ∧
      (s.k%2≠1 ∨ s.j%3≠2) ∧
      doubleOuterMass (nestedDoubleParams a eps t)+2*(6*t+9)≤doubleOuterMass s+2*s.b := by
  let s := nestedDoubleParams a eps t
  have hj : s.j≤s.k := by dsimp [s,nestedDoubleParams]; omega
  have hr : s.rho≤1 := by dsimp [s,nestedDoubleParams]; omega
  have hm : 24≤doubleOuterMass s := by unfold doubleOuterMass; dsimp [s,nestedDoubleParams]; omega
  have hsbal : 3*s.j≤2*s.k := by dsimp [s,nestedDoubleParams]; omega
  let L := t+3
  have hD : (doubleImbalance s).natAbs≤8*t := by
    rw [show s=nestedDoubleParams a eps t by rfl,nested_double_imbalance]
    omega
  have hpow : t<2^t := Nat.lt_two_pow_self
  have hpow' : 2^L=8*2^t := by
    dsimp [L]
    rw [Nat.pow_add]
    change 2^t*8=8*2^t
    exact Nat.mul_comm _ _
  have hD' : (doubleImbalance s).natAbs<2^L := by rw [hpow']; omega
  have hb : L+7≤s.b := by dsimp [L,s,nestedDoubleParams]; omega
  obtain ⟨steps,hs,h₁⟩ := nested_double_entry a eps t ha
  obtain ⟨n,u,hn,hchain,hk,hb',hj',hr',hout⟩ := double_active_exit_safe s L hj hr hm hD' hb
  obtain ⟨m,hm',h₂⟩ := double_even_chain_run hchain (3*t+1) 0
  have hb'' := double_chain_inner hchain
  have hbs : 5*t+6≤u.b := by dsimp [s,nestedDoubleParams,L] at hb'' hn; omega
  have hmass := double_chain_total_mass hchain
  have hmass' : doubleOuterMass s+2*(6*t+9)≤doubleOuterMass u+2*u.b := by
    have hs : s.b=6*t+9 := rfl
    omega
  exact ⟨steps+m,u,by omega,chain h₁ h₂,hk,hbs,double_chain_strong_balance hchain hsbal,hr',hout,hmass'⟩

theorem large_frame_mass_post (b u z marker : Nat) (hb : 14≤b) (hz : 2≤z) (hm : marker≤1) :
    ∃ n c, 0<n ∧ run n (payloadFrame b u z marker 0)=some c ∧ PostDoubleCut (2*b+u+3*z-2) c := by
  have hc : marker=0 ∨ marker=1 := by omega
  rcases hc with h0|h1
  · subst marker
    obtain ⟨n,c,hn,hr,ho⟩ := payload_frame_plain b u z 0 (by omega) (by omega) (by omega)
    exact ⟨n,c,hn,hr,.suffix (suffixOutcome_weaken (by unfold terminalSize; simp; omega) ho)⟩
  · subst marker
    obtain ⟨n,c,hn,hr,ho⟩ := payload_frame_marked b u z 0 (by omega) hz (by omega) (by omega)
    exact ⟨n,c,hn,hr,.frameCut (generalFrame_weaken (by omega) ho)⟩

theorem nested_odd_defect_mass_post (a eps t : Nat) (ha : a%2=1) (he : eps≤1) (ht : 2≤t) :
    ∃ n c, 0<n ∧
      run n (B1 (P (3*a) (ZZ (Ones (4+eps)
        (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank)))=some c ∧
      PostDoubleCut (15*t+17) c := by
  let l := P (6*t+9) (J t (cons true blank))
  let d := (3*a)/2
  have hkd : 3*a=2*d+1 := by dsimp [d]; omega
  let e := (d+6+eps)/3
  let s := (d+6+eps)%3
  let z := e+d+eps+2
  have hes : d+6+eps=3*e+s := by dsimp [e,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have h₁ := odd_defect_uniform d eps (4+eps) 0 e s (by omega) (by omega) l
  change run (oddDefectClock d 0 e) (B1 (P (2*d+1) (ZZ (Ones (4+eps) l))) (K (Z eps blank))) =
    some (C0 (Ones s l) (Z z blank)) at h₁
  rw [←hkd] at h₁
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  have hl : J t (cons true blank)=Ones (3*t+1) (terminalTail 0) := by
    rw [j_ones]
    change Ones (3*t) (Ones 1 blank)=Ones (3*t+1) blank
    exact rep_add [true] (3*t) 1 blank
  rcases hcases with h0|h1|h2
  · rw [h0] at h₁
    have h₂ := c0_nonterminal_zero (6*t+7) (J t (cons true blank)) (Z z blank)
    rw [show 6*t+7+2=6*t+9 by omega] at h₂
    obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_mass_post (6*t+7) (3*t+1) z 1 (by omega) (by omega) (by omega)
    unfold payloadFrame at h₃
    rw [←hl] at h₃
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,postDouble_weaken (by omega) ho⟩
  · rw [h1] at h₁
    have h₂ := c0_nonterminal_one (6*t+9) (J t (cons true blank)) (Z z blank)
    obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_mass_post (6*t+9) (3*t+1) z 0 (by omega) (by omega) (by omega)
    unfold payloadFrame at h₃
    rw [←hl] at h₃
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,postDouble_weaken (by omega) ho⟩
  · rw [h2] at h₁
    have h₂ := c0_nonterminal_two (6*t+8) (J t (cons true blank)) (Z z blank)
    rw [show 6*t+8+1=6*t+9 by omega] at h₂
    obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_mass_post (6*t+8) (3*t+1) z 1 (by omega) (by omega) (by omega)
    unfold payloadFrame at h₃
    rw [←hl] at h₃
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,postDouble_weaken (by omega) ho⟩

theorem nested_double_small_mass_exit (a eps t : Nat) (ha : a%2=0) (ha' : a<4)
    (he : eps≤1) (ht : 1≤t) (hbal : 6*a+3*eps+4≤2+2*t) :
    ∃ steps c, 0<steps ∧
      run steps (B1 (P (3*a) (ZZ (Ones (4+eps)
        (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank))) =
      some c ∧ PostDoubleCut (15*t+17) c := by
  obtain ⟨n,hn,hr⟩ := nested_double_entry a eps t ha
  have hac : a=0 ∨ a=2 := by omega
  have hec : eps=0 ∨ eps=1 := by omega
  rcases hac with h0|h2 <;> rcases hec with e0|e1
  · subst a; subst eps
    change run n _=some (doubleSection 3 1 (6*t+9) (3*t+1) 0 0) at hr
    have h₁ := double_one_corridor 3 0 (6*t+9) (3*t+1) 0 0 (by omega) (by omega)
    obtain ⟨m,c,hm,h₂,ho⟩ := corridor_initial_reduce (6*t+9-1) (3*t+1) 4 1 0
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain hr h₁) h₂,.corridorCut (corridorCut_weaken (by unfold terminalSize; simp; omega) ho)⟩
  · subst a; subst eps
    change run n _=some (doubleSection 3 2 (6*t+9) (3*t+1) 1 0) at hr
    have h₁ := tiny_double (P (6*t+8) (Ones (3*t+1) (terminalTail 0)))
    rw [Padd,Padd] at h₁
    rw [show 1+(6*t+8)=6*t+9 by omega] at h₁
    refine ⟨_,_,by omega,chain hr h₁,.suffix (.terminal _ _ 1 0 (by omega) (by omega) (by omega) (by omega) ?_)⟩
    unfold terminalSize
    simp
    omega
  · subst a; subst eps
    change run n _=some (doubleSection 6 4 (6*t+9) (3*t+1) 1 0) at hr
    have h₁ := double_one_corridor 6 1 (6*t+9) (3*t+1) 1 0 (by omega) (by omega)
    obtain ⟨m,c,hm,h₂,ho⟩ := corridor_initial_reduce (6*t+9-1) (3*t+1) 9 2 0
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain hr h₁) h₂,.corridorCut (corridorCut_weaken (by unfold terminalSize; simp; omega) ho)⟩
  · subst a; subst eps
    change run n _=some (doubleSection 9 5 (6*t+9) (3*t+1) 0 0) at hr
    let s : DoubleParams := ⟨9,5,6*t+9,0⟩
    let v : DoubleParams := ⟨12,2,6*t+8,0⟩
    have hlink : DoubleEvenLink s v := by
      refine ⟨4,1,3,?_⟩
      dsimp [s,v]
      omega
    obtain ⟨m,hm,h₁⟩ := double_even_link_run hlink (3*t+1) 0
    dsimp [s,v] at h₁
    obtain ⟨p,c,hp,h₂,ho⟩ := double_nonrepeat_reduce 12 2 (6*t+8) (3*t+1) 0 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨w,e,h₃,he'⟩ := double_nonrepeat_discharge ho
    have hmass : 15*t+17≤2*12+2+2*(6*t+8)+(3*t+1)+terminalSize 0+3*0+1-3 := by
      unfold terminalSize
      simp
      omega
    have hweaken : ∀ {a b : Nat} {c : Config}, a≤b → PostDoubleCut b c → PostDoubleCut a c := by
      intro a b c hab hh
      cases hh with
      | «section» h => exact .section (markedOutcome_weaken hab h)
      | suffix h => exact .suffix (suffixOutcome_weaken hab h)
      | frameCut h => exact .frameCut (generalFrame_weaken hab h)
      | corridorCut h => exact .corridorCut (corridorCut_weaken hab h)
    exact ⟨_,e,by omega,chain (chain (chain hr h₁) h₂) h₃,hweaken hmass he'⟩

theorem critical_inner_even_mass_post (t q : Nat) (ht : 2≤t) (hbal : 3*q+1≤2+2*t) :
    ∃ n c, 0<n ∧ run n (inner t 0 (K (Z q blank)))=some c ∧ PostDoubleCut (15*t+17) c := by
  let l := P (6*t+9) (J t (cons true blank))
  by_cases hq : q=0
  · subst q
    have h₁ := zero_nested_zero26 (P (6*t+8) (J t (cons true blank)))
    rw [Padd,show 1+(6*t+8)=6*t+9 by omega] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := large_frame_mass_post (6*t+8) (3*t+1) 2 1 (by omega) (by omega) (by omega)
    have hl : J t (cons true blank)=Ones (3*t+1) (terminalTail 0) := by
      rw [j_ones]
      change Ones (3*t) (Ones 1 blank)=Ones (3*t+1) blank
      exact rep_add [true] (3*t) 1 blank
    unfold payloadFrame at h₂
    rw [←hl] at h₂
    exact ⟨_,c,by omega,chain h₁ h₂,postDouble_weaken (by omega) ho⟩
  · let a := (q-1)/2
    let eps := (q-1)%2
    have hqe : q=2*a+1+eps := by dsimp [a,eps]; omega
    have he : eps≤1 := by dsimp [eps]; omega
    have hdefect : ∃ n, 0<n ∧ run n (inner t 0 (K (Z q blank)))=
        some (B1 (P (3*a) (ZZ (Ones (4+eps) l))) (K (Z eps blank))) := by
      have hc : eps=0 ∨ eps=1 := by omega
      rcases hc with h0|h1
      · have h := nested_odd_triples_core a l
        rw [show 2*a+1=q by omega] at h
        rw [h0]
        exact ⟨_,by omega,h⟩
      · have h := nested_even_triples_core a l
        rw [show 2*a+2=q by omega] at h
        rw [h1]
        exact ⟨_,by omega,h⟩
    obtain ⟨p,hp,h₁⟩ := hdefect
    by_cases ha : a%2=0
    · by_cases ha' : 4≤a
      · obtain ⟨n,s,hn,h₂,hk,hb,hj,hr,hnot,hMass⟩ := nested_double_quantitative_exit a eps t ha ha' (by omega) he
        obtain ⟨m,c,hm,h₃,ho⟩ := double_nonrepeat_reduce s.k s.j s.b (3*t+1) s.rho 0 hk (by omega) hr (by omega) (by omega) hnot
        obtain ⟨v,e,h₄,he'⟩ := double_nonrepeat_discharge ho
        rw [show terminalSize 0=0 by rfl] at he'
        unfold doubleOuterMass at hMass
        exact ⟨_,e,by omega,chain (chain (chain h₁ h₂) h₃) h₄,postDouble_weaken (by omega) he'⟩
      · obtain ⟨n,c,hn,h₂,ho⟩ := nested_double_small_mass_exit a eps t ha (by omega) he (by omega) (by omega)
        exact ⟨_,c,by omega,chain h₁ h₂,ho⟩
    · obtain ⟨n,c,hn,h₂,ho⟩ := nested_odd_defect_mass_post a eps t (by omega) he ht
      exact ⟨_,c,by omega,chain h₁ h₂,ho⟩

theorem critical_marked_scan_mass_post (k q rho : Nat) (hk : 14≤k)
    (hrho : rho≤1) (hb : 3*q+1≤k) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (Ones 1 (pairSuffix 1))) (V (2*rho) (K (Z q blank))))=some c ∧
      (BalancedSection (2*k+3*q+6+3*rho) c ∨ PostDoubleCut (2*k+3*q+6+3*rho) c) := by
  let t := (k+2*rho-2)/2
  let r := (k+2*rho-2)%2
  have ht : 2≤t := by dsimp [t]; omega
  have hkr : k+2*rho=2+(r+2*t) := by dsimp [t,r]; omega
  have hc : r=0 ∨ r=1 := by dsimp [r]; omega
  have h₁ := critical_scan_nested k q rho t r hkr
  rcases hc with h0|h1
  · rw [h0] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := critical_inner_even_mass_post t q ht (by omega)
    exact ⟨_,c,by omega,chain h₁ h₂,.inr (postDouble_weaken (by omega) ho)⟩
  · rw [h1] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := critical_inner_odd_balanced t q ht
    exact ⟨_,c,by omega,chain h₁ h₂,.inl (balanced_weaken (by omega) ho)⟩

/-- Join the new wide-corridor cut to the same critical phase as the
    original marked pair. No additional unproved case is introduced. -/
theorem wide_critical_mass_post (k q rho b tag : Nat) (hk : 14≤k) (hrho : rho≤1)
    (hb : 2≤b) (hB : b≤7) (ht : tag≤1) (hbal : 3*(3*q+1)≤2*k) :
    ∃ n c, 0<n ∧ run n (doubleSection k (3*q+1) b 0 rho tag)=some c ∧
      (BalancedSection (2*k+3*q+1+2*b+3*tag+3*rho) c ∨ PostDoubleCut (2*k+3*q+1+2*b+3*tag+3*rho) c) := by
  obtain ⟨n,c,hn,h₁,ho⟩ := wide_critical_return k q rho b tag hk hrho hb hB ht hbal
  cases ho with
  | balanced hbal => exact ⟨_,_,hn,h₁,.inl hbal⟩
  | critical k' v hk' hv hm =>
    obtain ⟨p,e,hp,h₂,he⟩ := critical_marked_scan_mass_post k' v 0 hk' (by omega) hv
    rcases he with he|he
    · exact ⟨_,e,by omega,chain h₁ h₂,.inl (balanced_weaken (by omega) he)⟩
    · exact ⟨_,e,by omega,chain h₁ h₂,.inr (postDouble_weaken (by omega) he)⟩


#print axioms double_chain_total_mass
#print axioms nested_double_quantitative_exit
#print axioms critical_inner_even_mass_post
#print axioms critical_marked_scan_mass_post
#print axioms wide_critical_mass_post
end H215
