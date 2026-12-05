import H215CorridorReduce
namespace H215
set_option maxHeartbeats 1000000
/-- These two fixed prefixes never inspect the suffix beyond the alternating
corridor's delimiter. In particular no right triple need be present. -/
theorem terminal_marker_zero21 (b : Nat) (w : Tape) :
    run 21 (B1 blank (cons false (V (b+3) (cons false w)))) =
    some (A0 (pre [true,true,false,true,false,false,true] blank) (V (b+2) (cons false w))) := by rfl

theorem marked_one_zero31 (b : Nat) (w : Tape) :
  run 31 (B1 (cons true blank) (cons false (V (b+3) (cons false w)))) =
  some (C1 (cons false (Ones 4 (P 1 markTail))) (V (b+2) (cons false w))) := by rfl

attribute [local irreducible] run
theorem terminal_defect_suffix_general (k q p : Nat) (hk : 5≤k) (w : Tape) :
    ∃ t c, 0<t ∧ run t (B1 (P k (ZZ (Ones p blank))) (K (Z q w))) = some c ∧
      SuffixOutcome w (2*k+3*q+p+3) c := by
  let d := k/2
  by_cases he : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    have hd : 3≤d := by omega
    let a := (d+q)/2
    let r := (d+q)%2
    have hsum : d+q=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h := even_defect_general_w d q a r hsum hd (Ones p blank) w
    have hl : Ones (d-3) (Ones p blank) = Ones (d-3+p) blank := rep_add [true] (d-3) p blank
    rw [hl,←hkd] at h
    exact ⟨_,_,by omega,h,.terminal _ _ r 0 (by omega) hr (by omega) (by omega)
      (by simp [terminalSize]; omega)⟩
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p)/3
    let s := (d+2+p)%3
    let z := e+d+q+2
    let a := (z-c0Eat s)/2
    let r := (z-c0Eat s)%2
    have hes : d+2+p=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hce : c0Eat s≤2 := by unfold c0Eat; split <;> omega
    have hzr : z=c0Eat s+2*a+r := by dsimp [a,r,z]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 3≤c0Base s+3*a := by
      by_cases h : s=2 <;> simp only [c0Base,c0Eat,h,ite_true,ite_false] at * <;> omega
    have hgrowth : 2*k+3*q+p+3≤2*(c0Base s+3*a)+3*r+c0Size s := by
      by_cases h : s=2 <;> simp only [c0Base,c0Eat,c0Size,h,ite_true,ite_false] at * <;> omega
    have h₁ := odd_defect_unary_tail_w d q p e s hes blank w
    rw [←hkd,show e+d+q+2=z by rfl,hzr] at h₁
    exact ⟨_,_,by omega,chain h₁ (c0_exit_suffix s a r hs w),
      c0_suffix_outcome s a r _ w hr hlarge hgrowth⟩

theorem pair_defect_suffix_general (k q p tag : Nat) (hk : 5≤k) (htag : tag≤1) (w : Tape) :
    ∃ t c, 0<t ∧ run t (B1 (P k (ZZ (Ones p (pairSuffix tag)))) (K (Z q w))) = some c ∧
      SuffixOutcome w (2*k+3*q+p+2+3*tag+3) c := by
  let d := k/2
  by_cases he : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    have hd : 3≤d := by omega
    let a := (d+q)/2
    let r := (d+q)%2
    have hsum : d+q=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h := even_defect_general_w d q a r hsum hd (Ones p (pairSuffix tag)) w
    have hl : Ones (d-3) (Ones p (pairSuffix tag)) = Ones (d-3+p) (pairSuffix tag) :=
      rep_add [true] (d-3) p (pairSuffix tag)
    rw [hl,←hkd] at h
    exact ⟨_,_,by omega,h,.pair _ _ r tag (by omega) hr htag (by omega)⟩
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p)/3
    let s := (d+2+p)%3
    let z := e+d+q+2
    let a := (z-3+pairEmit tag s)/2
    let r := (z-3+pairEmit tag s)%2
    have hes : d+2+p=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : z=e+d+q+2 := rfl
    have hz3 : 3≤z := by omega
    have ha : z-3+pairEmit tag s=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 3≤pairOutBase tag s+3*a := by
      have ht : tag=0 ∨ tag=1 := by omega
      have hst : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases ht with ht|ht <;> rcases hst with hst|hst|hst <;>
        simp [pairOutBase,pairEmit,ht,hst] at ha ⊢ <;> omega
    have hgrowth : 2*k+3*q+p+2+3*tag+3≤2*(pairOutBase tag s+3*a)+pairOutSize tag s+3*r := by
      have ht : tag=0 ∨ tag=1 := by omega
      have hst : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases ht with ht|ht <;> rcases hst with hst|hst|hst <;>
        simp [pairOutBase,pairOutSize,pairEmit,ht,hst] at ha ⊢ <;> omega
    have h₁ := odd_defect_unary_tail_w d q p e s hes (pairSuffix tag) w
    rw [←hkd,←hz] at h₁
    exact ⟨_,_,by omega,chain h₁ (pair_return_suffix tag s z a r htag hs hz3 ha w),
      pair_suffix_outcome tag s a r _ w htag hs hr hlarge hgrowth⟩


theorem marked_one_bridge_zero (b : Nat) (w : Tape) :
  run (4*b+42) (B1 (cons true blank) (cons false (V (b+3) (cons false w)))) =
  some (B1 (P b (ZZ (Ones 4 (P 1 markTail)))) (K w)) := by
  have h₁ := marked_one_zero31 b w
  have hR : V (b+2) (cons false w) = cons true (P (b+1) (ZZ w)) := alignV (b+1) w
  rw [hR] at h₁
  have h₂ := c_sweep (b+1) (cons false (Ones 4 (P 1 markTail))) (ZZ w)
  rw [two_left_align] at h₂
  have h₃ := c_back (P b (ZZ (Ones 4 (P 1 markTail)))) w
  have h := chain (chain h₁ h₂) h₃
  rw [show 31+4*(b+1)+7=4*b+42 by omega] at h
  exact h


theorem marked_corridor_zero (b : Nat) (w : Tape) :
    run (10*b+126)
      (A0 (pre [true,true,false,true,false,false,true] blank) (V (b+2) (cons false w))) =
    some (B1 (P (b+3) (ZZ (Ones 2 blank))) (K (Z 1 w))) := by
  have h₂ := inner_mark73 (V b (cons false w))
  rw [Vadd,show 2+b=b+2 by omega] at h₂
  rw [inner_zeroV] at h₂
  let l := P 4 (ZZ (cons true blank))
  have h₃ := inner_one l (P b (ZZ w))
  rw [← alignV] at h₃
  have h₄ := b_drain_general 0 (b+1) l w
  simp only [Nat.zero_add] at h₄
  have hp0 (v : Tape) : P 0 v = v := by rfl
  rw [hp0] at h₄
  change run (6*(b+1)+9) _ = some (B1 l (V (b+1) (cons false (Z 1 w)))) at h₄
  have h₅ := b_sweep 4 (ZZ (cons true blank)) (V (b+1) (cons false (Z 1 w)))
  rw [Vadd,show 4+(b+1)=b+5 by omega] at h₅
  have h₆ := inner_six (V (b+4) (cons false (Z 1 w)))
  rw [Vadd,show 1+(b+4)=b+5 by omega] at h₆
  have hh : V (b+5) (cons false (Z 1 w)) =
      cons true (P (b+4) (ZZ (Z 1 w))) := alignV (b+4) (Z 1 w)
  have he : C1 (cons false (pre [true,true] blank)) (V (b+5) (cons false (Z 1 w))) =
      C1 (cons false (pre [true,true] blank)) (cons true (P (b+4) (ZZ (Z 1 w)))) := by rw [hh]
  rw [he] at h₆
  have h₇ := c_sweep (b+4) (cons false (pre [true,true] blank)) (ZZ (Z 1 w))
  have hs (v : Tape) : pre [true] v = cons true v := by rfl
  rw [hs,two_left_align (b+3) (pre [true,true] blank)] at h₇
  have h₈ := c_back (P (b+3) (ZZ (pre [true,true] blank))) (Z 1 w)
  have h := chain (chain (chain (chain (chain (chain h₂ h₃) h₄) h₅) h₆) h₇) h₈
  rw [show 73+1+(6*(b+1)+9)+2*4+6+4*(b+4)+7=10*b+126 by omega] at h
  exact h

theorem terminal_one_bridge_zero (b : Nat) (w : Tape) :
    run (10*b+147) (B1 blank (cons false (V (b+3) (cons false w)))) =
    some (B1 (P (b+3) (ZZ (Ones 2 blank))) (K (Z 1 w))) := by
  have h := chain (terminal_marker_zero21 b w) (marked_corridor_zero b w)
  rw [show 21+(10*b+126)=10*b+147 by omega] at h
  exact h

/-- A zero-prefixed arbitrary suffix is sufficient: one defect shuttle
creates the first right triple needed for the terminal return. -/
theorem terminal_defect_zero (k q p : Nat) (hk : 7≤k) (w : Tape) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p blank))) (cons false (Z q w)))=some c ∧
      SuffixOutcome w (2*k+3*q+p) c := by
  by_cases hq : q=0
  · subst q
    have h₁ := defect_general (k-2) 0 (Ones p blank) w
    rw [show k-2+2=k by omega] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_general (k-2) 0 (p+1) (by omega) w
    exact ⟨_,_,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
  · have hq' : q=q-1+1 := by omega
    obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_general k (q-1) p (by omega) w
    rw [hq']
    exact ⟨_,_,hn,h₂,suffixOutcome_weaken (by omega) ho⟩

theorem pair_defect_zero (k q p tag : Nat) (hk : 7≤k) (ht : tag≤1) (w : Tape) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p (pairSuffix tag)))) (cons false (Z q w)))=some c ∧
      SuffixOutcome w (2*k+3*q+p+2+3*tag) c := by
  by_cases hq : q=0
  · subst q
    have h₁ := defect_general (k-2) 0 (Ones p (pairSuffix tag)) w
    rw [show k-2+2=k by omega] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_suffix_general (k-2) 0 (p+1) tag (by omega) ht w
    exact ⟨_,_,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
  · have hq' : q=q-1+1 := by omega
    obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_suffix_general k (q-1) p tag (by omega) ht w
    rw [hq']
    exact ⟨_,_,hn,h₂,suffixOutcome_weaken (by omega) ho⟩

theorem terminal_one_scan_zero (k q : Nat) (hk : 2≤k) (w : Tape) :
    run ((6*k+9)*q+2*k+5+(10*(k-2)+147))
      (B1 (P k (J q (cons true blank))) (cons false w)) =
    some (B1 (P (k+1) (ZZ (Ones 2 blank))) (K (Z (q+1) w))) := by
  have h₁ := one_zero_block k q 0 blank w
  simp only [Nat.add_zero] at h₁
  unfold pushCorridor at h₁
  have he : pre [true,false,false] blank=cons true blank := by
    change cons true (ZZ blank)=cons true blank
    rw [show ZZ blank=blank by simp only [ZZ,pre,List.foldr,terminal_one_blank0]]
  rw [he] at h₁
  have h₂ := terminal_one_bridge_zero (k-2) (Z q w)
  rw [show k-2+3=k+1 by omega,show Z 1 (Z q w)=Z (q+1) w from (rep_add [true,false,true] 1 q w).trans (congrArg (fun n => Z n w) (by omega))] at h₂
  exact chain h₁ h₂

theorem marked_one_scan_zero (k q : Nat) (hk : 2≤k) (w : Tape) :
    run ((6*k+9)*q+2*k+5+(4*(k-2)+42))
      (B1 (P k (J q (Ones 1 markTail))) (cons false w)) =
    some (B1 (P (k-2) (ZZ (Ones 4 (P 1 markTail)))) (K (Z q w))) := by
  have h₁ := one_zero_block k q 0 (cons true blank) w
  simp only [Nat.add_zero] at h₁
  unfold pushCorridor at h₁
  have he : pre [true,false,false] (cons true blank)=Ones 1 markTail := rfl
  rw [he] at h₁
  have h₂ := marked_one_bridge_zero (k-2) (Z q w)
  rw [show k-2+3=k+1 by omega] at h₂
  exact chain h₁ h₂

theorem zero_drain (k q : Nat) (l w : Tape) :
    run ((6*k+9)*q) (B1 (P k (J q l)) (cons false w)) =
      some (B1 (P k l) (cons false (Z q w))) := by
  have h := b_drain_general_iter k 0 q l w
  simp only [Nat.add_zero] at h
  exact h

/-- All terminal tags with no right-triple assumption. The bound is
nominal; at most two cells of the terminal marker are normalized away. -/
theorem terminal_zero_scan_total (k j tag : Nat) (hk : 7≤k) (ht : tag≤2)
    (hj : tag=2 → j=0) (w : Tape) :
    ∃ n c, 0<n ∧ run n (B1 (P k (Ones j (terminalTail tag))) (cons false w))=some c ∧
      SuffixOutcome w (2*k+j+terminalSize tag-2) c := by
  let q := j/3
  let s := j%3
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j (terminalTail tag)=J q (Ones s (terminalTail tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (terminalTail tag)) hjs).trans (rep_add [true] (3*q) s (terminalTail tag)).symm
  have hblank : ZZ blank=blank := by change cons false (cons false blank)=blank; simp only [terminal_one_blank0]
  have hcases : tag=0 ∨ tag=1 ∨ tag=2 := by omega
  rcases hcases with rfl|rfl|rfl
  · rw [show terminalTail 0=blank by rfl] at hL ⊢
    rw [show terminalSize 0=0 by rfl]
    rw [hL]
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h0|h1|h2
    · rw [h0]
      have h₁ := zero_drain k q blank w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_zero k q 0 hk w
      rw [show ZZ (Ones 0 blank)=blank from hblank] at h₂
      exact ⟨_,_,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
    · rw [h1]
      have h₁ := terminal_one_scan_zero k q (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_general (k+1) (q+1) 2 (by omega) w
      exact ⟨_,_,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
    · rw [h2]
      have htwo : Ones 2 blank=pre [true,true,false] blank := by
        change cons true (cons true blank)=cons true (cons true (cons false blank))
        rw [terminal_one_blank0]
      rw [htwo]
      have h₁ := zero_drain k q (pre [true,true,false] blank) w
      have h₂ := two_general (k-1) 0 blank (Z q w)
      simp only [Nat.add_zero] at h₂
      rw [show k-1+1=k by omega,show Z 1 (Z q w)=Z (q+1) w from (rep_add [true,false,true] 1 q w).trans (congrArg (fun n => Z n w) (by omega))] at h₂
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_suffix_general (k-1) q 0 (by omega) w
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,suffixOutcome_weaken (by omega) ho⟩
  · rw [show terminalTail 1=markTail by rfl] at hL ⊢
    rw [show terminalSize 1=3 by rfl]
    rw [hL]
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h0|h1|h2
    · rw [h0]
      have h₁ := zero_drain k q markTail w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_zero k q 1 hk w
      exact ⟨_,_,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
    · rw [h1]
      have h₁ := marked_one_scan_zero k q (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_suffix_general (k-2) q 4 1 (by omega) (by omega) w
      exact ⟨_,_,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
    · rw [h2]
      have he : Ones 2 markTail=pre [true,true,false] (pairSuffix 0) := rfl
      rw [he]
      have h₁ := zero_drain k q (pre [true,true,false] (pairSuffix 0)) w
      have h₂ := two_general (k-1) 0 (pairSuffix 0) (Z q w)
      simp only [Nat.add_zero] at h₂
      rw [show k-1+1=k by omega,show Z 1 (Z q w)=Z (q+1) w from (rep_add [true,false,true] 1 q w).trans (congrArg (fun n => Z n w) (by omega))] at h₂
      obtain ⟨n,c,hn,h₃,ho⟩ := pair_defect_suffix_general (k-1) q 0 0 (by omega) (by omega) w
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,suffixOutcome_weaken (by omega) ho⟩
  · have hj0 := hj rfl
    rw [hj0,show terminalSize 2=11 by rfl]
    obtain ⟨n,c,hn,h,ho⟩ := pair_defect_zero k 0 4 1 hk (by omega) w
    exact ⟨_,_,hn,h,suffixOutcome_weaken (by omega) ho⟩

#print axioms terminal_zero_scan_total
end H215
