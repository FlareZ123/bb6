import H215TinyDouble
namespace H215
attribute [local irreducible] run
theorem large_frame_post (b u z marker : Nat) (hb : 14≤b) (hz : 2≤z) (hm : marker≤1) :
    ∃ n c, 0<n ∧ run n (payloadFrame b u z marker 0)=some c ∧ PostDoubleCut 32 c := by
  have hc : marker=0 ∨ marker=1 := by omega
  rcases hc with h0|h1
  · subst marker
    obtain ⟨n,c,hn,hr,ho⟩ := payload_frame_plain b u z 0 (by omega) (by omega) (by omega)
    exact ⟨n,c,hn,hr,.suffix (suffixOutcome_weaken (by unfold terminalSize; simp; omega) ho)⟩
  · subst marker
    obtain ⟨n,c,hn,hr,ho⟩ := payload_frame_marked b u z 0 (by omega) hz (by omega) (by omega)
    exact ⟨n,c,hn,hr,.frameCut (generalFrame_weaken (by omega) ho)⟩

theorem nested_odd_defect_post (a eps t : Nat) (ha : a%2=1) (he : eps≤1) (ht : 2≤t) :
    ∃ n c, 0<n ∧
      run n (B1 (P (3*a) (ZZ (Ones (4+eps)
        (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank)))=some c ∧
      PostDoubleCut 32 c := by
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
    obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_post (6*t+7) (3*t+1) z 1 (by omega) (by omega) (by omega)
    unfold payloadFrame at h₃
    rw [←hl] at h₃
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩
  · rw [h1] at h₁
    have h₂ := c0_nonterminal_one (6*t+9) (J t (cons true blank)) (Z z blank)
    obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_post (6*t+9) (3*t+1) z 0 (by omega) (by omega) (by omega)
    unfold payloadFrame at h₃
    rw [←hl] at h₃
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩
  · rw [h2] at h₁
    have h₂ := c0_nonterminal_two (6*t+8) (J t (cons true blank)) (Z z blank)
    rw [show 6*t+8+1=6*t+9 by omega] at h₂
    obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_post (6*t+8) (3*t+1) z 1 (by omega) (by omega) (by omega)
    unfold payloadFrame at h₃
    rw [←hl] at h₃
    exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩

theorem postDouble_weaken {a b : Nat} {c : Config} (h : a≤b) (hc : PostDoubleCut b c) :
    PostDoubleCut a c := by
  cases hc with
  | «section» h₁ => exact .section (markedOutcome_weaken h h₁)
  | suffix h₁ => exact .suffix (suffixOutcome_weaken h h₁)
  | frameCut h₁ => exact .frameCut (generalFrame_weaken h h₁)
  | corridorCut h₁ => exact .corridorCut (corridorCut_weaken h h₁)

/-- Every balanced critical marked pair, with no parity or small-q
exceptions, reaches a counted normalized cut. This is not yet a
nonhalting invariant: the four residual grammars remain to be closed. -/
theorem critical_balanced_all_post (k q rho : Nat) (hk : 7≤k) (hrho : rho≤1)
    (hj : 3*q+1≤k) (hm : 32≤2*k+3*q+6+3*rho) :
    ∃ n c, 0<n ∧ run n (pairSection k (3*q+1) rho 1)=some c ∧ PostDoubleCut 32 c := by
  by_cases hpar : k%2=0
  · let t := (k+2*rho-2)/2
    have hkr : k+2*rho=2+2*t := by dsimp [t]; omega
    have ht : 2≤t := by omega
    have h₁ := critical_pair_nested k q rho t 0 hrho (by omega)
    by_cases hq : q=0
    · subst q
      have h₂ := zero_nested_zero26 (P (6*t+8) (J t (cons true blank)))
      rw [Padd,show 1+(6*t+8)=6*t+9 by omega] at h₂
      obtain ⟨n,c,hn,h₃,ho⟩ := large_frame_post (6*t+8) (3*t+1) 2 1 (by omega) (by omega) (by omega)
      have hl : J t (cons true blank)=Ones (3*t+1) (terminalTail 0) := by
        rw [j_ones]
        change Ones (3*t) (Ones 1 blank)=Ones (3*t+1) blank
        exact rep_add [true] (3*t) 1 blank
      unfold payloadFrame at h₃
      rw [←hl] at h₃
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩
    · let a := (q-1)/2
      let eps := (q-1)%2
      have hqe : q=2*a+1+eps := by dsimp [a,eps]; omega
      have he : eps≤1 := by dsimp [eps]; omega
      by_cases ha : a%2=0
      · obtain ⟨n,c,m,hn,hm',hr,ho⟩ := critical_balanced_even_complete k q rho t a eps hrho hkr hj hqe he ha
        exact ⟨n,c,hn,hr,postDouble_weaken hm' ho⟩
      · obtain ⟨n,c,hn,h₃,ho⟩ := nested_odd_defect_post a eps t (by omega) he ht
        have hc : eps=0 ∨ eps=1 := by omega
        rcases hc with h0|h1
        · have h₂ := nested_odd_triples_core a (P (6*t+9) (J t (cons true blank)))
          rw [show 2*a+1=q by omega] at h₂
          rw [h0] at h₃
          exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩
        · have h₂ := nested_even_triples_core a (P (6*t+9) (J t (cons true blank)))
          rw [show 2*a+2=q by omega] at h₂
          rw [h1] at h₃
          exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩
  · let t := (k+2*rho-3)/2
    have hkr : k+2*rho=2+(1+2*t) := by dsimp [t]; omega
    obtain ⟨n,c,hn,hr,ho⟩ := critical_pair_odd_total k q rho t hrho hkr hk
    exact ⟨n,c,hn,hr,.section (markedOutcome_weaken (by omega) (.terminal ho))⟩

theorem lift_critical_balanced_all_post {c : BB6Coverage.Config} (k q rho : Nat) (hk : 7≤k) (hrho : rho≤1)
    (hj : 3*q+1≤k) (hm : 32≤2*k+3*q+6+3*rho) (hc : relative c = pairSection k (3*q+1) rho 1) :
    ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧ PostDoubleCut 32 (relative e) := by
  obtain ⟨n,d,hn,hr,ho⟩ := critical_balanced_all_post k q rho hk hrho hj hm
  have h' : run n (relative c)=some d := by rw [hc]; exact hr
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ ho⟩

#print axioms critical_balanced_all_post
#print axioms lift_critical_balanced_all_post
end H215
