import H215WideCorr
namespace H215
set_option maxHeartbeats 2000000
attribute [local irreducible] run

/-- The cubic critical phase starts after the unary drain. This permits
    entry from a transported corridor with an already accumulated stack. -/
theorem critical_scan_nested (k q rho t r : Nat)
    (hkr : k+2*rho=2+(r+2*t)) :
    run (2*k+278+innerTotal t)
      (B1 (P k (Ones 1 (pairSuffix 1))) (V (2*rho) (K (Z q blank)))) =
    some (inner t r (K (Z q blank))) := by
  let l := pre [true,false,true,false,false,true] blank
  let w := K (Z q blank)
  have h₁ := b_sweep k l (V (2*rho) w)
  rw [Vadd,hkr,←Vadd] at h₁
  exact chain (chain h₁ (critical_seed278 (V (r+2*t) w))) (inner_iter t r w)

/-- Odd critical corridors return directly to the strengthened balanced
    grammar with a quantitative mass bound, independently of q. -/
theorem critical_inner_odd_balanced (t q : Nat) (ht : 2≤t) :
    ∃ n c, 0<n ∧ run n (inner t 1 (K (Z q blank)))=some c ∧
      BalancedSection (15*t+3*q+35) c := by
  let l := P (6*t+12) (J (t+1) (cons true blank))
  have h₁ := inner_last t (K (Z q blank))
  by_cases hq : q=0
  · subst q
    have h₂ := last_marker_zero26 l
    dsimp [l] at h₂
    rw [Padd,show 4+(6*t+12)=6*t+16 by omega] at h₂
    have h₃ := terminal_one_scan (6*t+16) (t+1) 0 0 (by omega)
    simp only [Nat.add_zero] at h₃
    rw [show 6*t+16+1=6*t+17 by omega,show t+1+2=t+3 by omega] at h₃
    obtain ⟨n,c,hn,h₄,ho⟩ := balanced_compact_defect (6*t+17) (t+3) 2 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [show compactSize 0=0 by rfl] at ho
    exact ⟨_,c,by omega,chain (chain (chain h₁ h₂) h₃) h₄,balanced_weaken (by omega) ho⟩
  · let a := (q-1)/2
    let r := (q-1)%2
    have ha : q=1+2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h₂ := last_marker22 l (Z (2*a) (Z r blank))
    have hz : Z 1 (Z (2*a) (Z r blank))=Z q blank := by
      have h : Z (2*a) (Z r blank)=Z (2*a+r) blank := rep_add [true,false,true] (2*a) r blank
      rw [h]
      exact (rep_add [true,false,true] 1 (2*a+r) blank).trans (congrArg (fun n => Z n blank) (by omega))
    dsimp [l] at h₂
    rw [hz,Padd,z_align] at h₂
    have h₃ := a_sweep (5+(6*t+12)) a (J (t+1) (cons true blank)) (cons true (Z r blank))
    have h := chain (chain h₁ h₂) h₃
    have hl : J (t+1) (cons true blank)=Ones (3*t+4) blank := by
      rw [j_ones]
      exact (rep_add [true] (3*(t+1)) 1 blank).trans (congrArg (fun n => Ones n blank) (by omega))
    rw [hl] at h
    exact ⟨_,_,by omega,h,.single (5+(6*t+12)+3*a) (3*t+4) r 0 hr (by omega) (by omega) (by omega)⟩

/-- Even cubic phase, independent of the entry route. The logarithmic
    double contraction is reused on the authentic generated parameters. -/
theorem critical_inner_even_post (t q : Nat) (ht : 2≤t) (hbal : 3*q+1≤2+2*t) :
    ∃ n c, 0<n ∧ run n (inner t 0 (K (Z q blank)))=some c ∧ PostDoubleCut 32 c := by
  let l := P (6*t+9) (J t (cons true blank))
  by_cases hq : q=0
  · subst q
    have h₁ := zero_nested_zero26 (P (6*t+8) (J t (cons true blank)))
    rw [Padd,show 1+(6*t+8)=6*t+9 by omega] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := large_frame_post (6*t+8) (3*t+1) 2 1 (by omega) (by omega) (by omega)
    have hl : J t (cons true blank)=Ones (3*t+1) (terminalTail 0) := by
      rw [j_ones]
      change Ones (3*t) (Ones 1 blank)=Ones (3*t+1) blank
      exact rep_add [true] (3*t) 1 blank
    unfold payloadFrame at h₂
    rw [←hl] at h₂
    exact ⟨_,c,by omega,chain h₁ h₂,ho⟩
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
      · obtain ⟨n,s,hn,h₂,hk,hb,hj,hr,hnot⟩ := nested_double_safe_exit a eps t ha ha' (by omega) he
        obtain ⟨m,c,hm,h₃,ho⟩ := double_nonrepeat_reduce s.k s.j s.b (3*t+1) s.rho 0 hk hb hr (by omega) (by omega) hnot
        obtain ⟨v,e,h₄,he'⟩ := double_nonrepeat_discharge ho
        rw [show terminalSize 0=0 by rfl] at he'
        exact ⟨_,e,by omega,chain (chain (chain h₁ h₂) h₃) h₄,postDouble_weaken (by omega) he'⟩
      · obtain ⟨n,c,hn,h₂,ho⟩ := nested_double_small_exit a eps t ha (by omega) he (by omega) (by omega)
        exact ⟨_,c,by omega,chain h₁ h₂,ho⟩
    · obtain ⟨n,c,hn,h₂,ho⟩ := nested_odd_defect_post a eps t (by omega) he ht
      exact ⟨_,c,by omega,chain h₁ h₂,ho⟩

/-- Every critical marked scan after accumulation of q triples reaches
    a normalized cut. Odd k returns directly to BalancedSection; even k
    retains the existing four post-double obligations. -/
theorem critical_marked_scan_post (k q rho : Nat) (hk : 14≤k)
    (hrho : rho≤1) (hb : 3*q+1≤k) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (Ones 1 (pairSuffix 1))) (V (2*rho) (K (Z q blank))))=some c ∧
      (BalancedSection (2*k+3*q+6+3*rho) c ∨ PostDoubleCut 32 c) := by
  let t := (k+2*rho-2)/2
  let r := (k+2*rho-2)%2
  have ht : 2≤t := by dsimp [t]; omega
  have hkr : k+2*rho=2+(r+2*t) := by dsimp [t,r]; omega
  have hc : r=0 ∨ r=1 := by dsimp [r]; omega
  have h₁ := critical_scan_nested k q rho t r hkr
  rcases hc with h0|h1
  · rw [h0] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := critical_inner_even_post t q ht (by omega)
    exact ⟨_,c,by omega,chain h₁ h₂,.inr ho⟩
  · rw [h1] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := critical_inner_odd_balanced t q ht
    exact ⟨_,c,by omega,chain h₁ h₂,.inl (balanced_weaken (by omega) ho)⟩

/-- Join the new wide-corridor cut to the same critical phase as the
    original marked pair. No additional unproved case is introduced. -/
theorem wide_critical_post (k q rho b tag : Nat) (hk : 14≤k) (hrho : rho≤1)
    (hb : 2≤b) (hB : b≤7) (ht : tag≤1) (hbal : 3*(3*q+1)≤2*k) :
    ∃ n c, 0<n ∧ run n (doubleSection k (3*q+1) b 0 rho tag)=some c ∧
      (BalancedSection (2*k+3*q+1+2*b+3*tag+3*rho) c ∨ PostDoubleCut 32 c) := by
  obtain ⟨n,c,hn,h₁,ho⟩ := wide_critical_return k q rho b tag hk hrho hb hB ht hbal
  cases ho with
  | balanced hbal => exact ⟨_,_,hn,h₁,.inl hbal⟩
  | critical k' v hk' hv hm =>
    obtain ⟨p,e,hp,h₂,he⟩ := critical_marked_scan_post k' v 0 hk' (by omega) hv
    rcases he with he|he
    · exact ⟨_,e,by omega,chain h₁ h₂,.inl (balanced_weaken (by omega) he)⟩
    · exact ⟨_,e,by omega,chain h₁ h₂,.inr he⟩

#print axioms critical_scan_nested
#print axioms critical_inner_odd_balanced
#print axioms critical_inner_even_post
#print axioms critical_marked_scan_post
#print axioms wide_critical_post
end H215
