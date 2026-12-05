import H215CriticalPost
namespace H215
attribute [local irreducible] run
theorem marked_defect_suffix_general (k q p : Nat) (hk : 6≤k) (w : Tape) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p markTail))) (K (Z q w)))=some c ∧
      SuffixOutcome w (2*k+3*q+p+6) c := by
  let d := k/2
  have hd : 3≤d := by dsimp [d]; omega
  by_cases hp : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    let a := (d+q)/2
    let r := (d+q)%2
    have ha : d+q=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h := even_defect_combined d p q a r ha (by omega) markTail w
    rw [←hkd] at h
    exact ⟨_,_,by omega,h,.terminal _ _ r 1 (by omega) hr (by omega) (by omega)
      (by simp [terminalSize]; omega)⟩
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p)/3
    let s := (d+2+p)%3
    let z := e+d+q+2
    let a := (z-1)/2
    let r := (z-1)%2
    have he : d+2+p=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : z=e+d+q+2 := rfl
    have ha : z-1=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h₁ := odd_defect_unary_tail_w d q p e s he markTail w
    rw [←hkd,←hz] at h₁
    have h₂ := c0_terminal_mark s hs (Z (z-3) w)
    have hi : Z 3 (Z (z-3) w) = Z z w :=
      (rep_add [true,false,true] 3 (z-3) w).trans (congrArg (fun n => Z n w) (by omega))
    have ho : Z 2 (Z (z-3) w) = Z (2*a) (Z r w) := by
      rw [show Z 2 (Z (z-3) w)=Z (2+(z-3)) w from rep_add [true,false,true] 2 (z-3) w,
          show Z (2*a) (Z r w)=Z (2*a+r) w from rep_add [true,false,true] (2*a) r w]
      congr 1; omega
    rw [hi,ho,z_align] at h₂
    have h₃ := a_sweep (markedExitBase s) a (terminalTail (markedExitTag s)) (cons true (Z r w))
    have hlarge : 3≤markedExitBase s+3*a := by
      have hh : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hh with h0|h1|h2 <;> simp [markedExitBase, *] <;> omega
    have hm : 2*k+3*q+p+6≤2*(markedExitBase s+3*a)+terminalSize (markedExitTag s)+3*r := by
      have hh : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hh with h0|h1|h2 <;> simp [markedExitBase,markedExitTag,terminalSize, *] <;> omega
    have ht : markedExitTag s≤2 := by unfold markedExitTag; split <;> omega
    exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.terminal _ 0 r _ hlarge hr ht (by omega) hm⟩

/-- Pair scans whose unary separator has residue 0 or 2 preserve arbitrary
    right suffixes; neither depends on the total mass being large. -/
theorem pair_suffix_even_residue (k j v tag : Nat) (hk : 7≤k) (ht : tag≤1)
    (hj : j%3≠1) (w : Tape) :
    ∃ n c, 0<n ∧ run n (B1 (P k (Ones j (pairSuffix tag))) (K (Z v w)))=some c ∧
      SuffixOutcome w (2*k+j+2+3*tag+3*v+1) c := by
  let q := j/3
  let s := j%3
  let l := if tag=0 then blank else markTail
  have hL : Ones j (pairSuffix tag) = J q (Ones s (pairSuffix tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (pairSuffix tag)) (by dsimp [q,s]; omega)).trans
      (rep_add [true] (3*q) s (pairSuffix tag)).symm
  have htail : pairSuffix tag=P 1 l := rfl
  have hz : Z q (Z v w)=Z (q+v) w := rep_add [true,false,true] q v w
  have hcases : s=0 ∨ s=2 := by dsimp [s] at *; omega
  rcases hcases with h0|h2
  · have h₁ := drain_iter k q (pairSuffix tag) (Z v w)
    rw [hz,htail,Padd] at h₁
    rw [hL,h0,htail]
    by_cases htag : tag=0
    · have hbl : l=ZZ (Ones 0 blank) := by
        dsimp [l]; rw [if_pos htag]; change blank=cons false (cons false blank)
        simp only [terminal_one_blank0]
      rw [hbl] at h₁ ⊢
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_general (k+1) (q+v) 0 (by omega) w
      exact ⟨_,c,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
    · have hmk : l=ZZ (Ones 1 blank) := by dsimp [l]; rw [if_neg htag]; rfl
      rw [hmk] at h₁ ⊢
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_general (k+1) (q+v) 1 (by omega) w
      exact ⟨_,c,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
  · have hl : Ones 2 (pairSuffix tag)=pre [true,true,false] (Ones 1 l) := by rw [htail]; rfl
    have h₁ := drain_iter k q (Ones 2 (pairSuffix tag)) (Z v w)
    rw [hz,hl] at h₁
    rw [hL,h2,hl]
    have h₂ := scan_two_suffix k (q+v) (by omega) (Ones 1 l) w
    by_cases htag : tag=0
    · have hbl : l=blank := by simp [l,htag]
      rw [hbl] at h₁ h₂ ⊢
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_suffix_general (k-1) (q+v+1) 1 (by omega) w
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,suffixOutcome_weaken (by omega) ho⟩
    · have hmk : l=markTail := by simp [l,htag]
      rw [hmk] at h₁ h₂ ⊢
      obtain ⟨n,c,hn,h₃,ho⟩ := marked_defect_suffix_general (k-1) (q+v+1) 1 (by omega) w
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,suffixOutcome_weaken (by omega) ho⟩

/-- After a payload scan on a right corridor, the next corridor step is
independent of the payload grammar. Either the corridor is absorbed or
two pairs are removed and three pairs are prepended to the new payload. -/
theorem corridor_recur {m z mass : Nat} {c : Config} (hm : 2≤m) (hz : 1≤z)
    (h : SuffixOutcome (V m (cons false (Z z blank))) mass c) :
    ∃ n e, 0<n ∧ run n c=some e ∧ CorridorCut (mass+2*m+3*z) e := by
  obtain ⟨l,r,hr,hl,heq⟩ := suffix_extract h
  rw [heq]
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with h0|h1
  · subst r
    have hh := corridor_long m l (Z z blank)
    exact ⟨_,_,by omega,hh,.closed (P m l) _ z (left_prepend m hl) hz (by omega)⟩
  · subst r
    have hh := corridor_open_odd (m-2) l (Z z blank)
    rw [show m-2+2=m by omega] at hh
    exact ⟨_,_,by omega,hh,.openCut (P 3 l) _ (m-2) z (left_prepend 3 hl) hz (by omega)⟩

theorem terminal_corridor_recur (k j m z tag : Nat) (hk : 7≤k) (hm : 2≤m) (hz : 1≤z)
    (ht : tag≤2) (hj : tag=2 → j=0) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (Ones j (terminalTail tag))) (K (V m (cons false (Z z blank)))))=some c ∧
      CorridorCut (2*k+j+terminalSize tag+1+2*m+3*z) c := by
  obtain ⟨n,d,hn,h₁,ho⟩ := terminal_suffix_scan_total k j 0 tag hk ht hj (V m (cons false (Z z blank)))
  obtain ⟨p,c,hp,h₂,he⟩ := corridor_recur hm hz ho
  exact ⟨_,c,by omega,chain h₁ h₂,corridorCut_weaken (by omega) he⟩

theorem pair_corridor_recur (k j m z tag : Nat) (hk : 7≤k) (hm : 2≤m) (hz : 1≤z)
    (ht : tag≤1) (hj : j%3≠1) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (Ones j (pairSuffix tag))) (K (V m (cons false (Z z blank)))))=some c ∧
      CorridorCut (2*k+j+2+3*tag+1+2*m+3*z) c := by
  obtain ⟨n,d,hn,h₁,ho⟩ := pair_suffix_even_residue k j 0 tag hk ht hj (V m (cons false (Z z blank)))
  obtain ⟨p,c,hp,h₂,he⟩ := corridor_recur hm hz ho
  exact ⟨_,c,by omega,chain h₁ h₂,corridorCut_weaken (by omega) he⟩

#print axioms corridor_recur
#print axioms terminal_corridor_recur
#print axioms pair_corridor_recur
#print axioms marked_defect_suffix_general
#print axioms pair_suffix_even_residue
end H215
