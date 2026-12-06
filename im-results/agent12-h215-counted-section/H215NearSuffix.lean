import H215CriticalMass
namespace H215
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] run

/-- A suffix cut with explicit separator slack. Five unary defect cells
    can exceed the strict balance by at most three; subsequent absorption
    restores the strict bound. -/
inductive NearSuffix (w : Tape) (mass : Nat) : Config → Prop
  | terminal (k j r tag : Nat) (hk : 3≤k) (hr : r≤1) (ht : tag≤2)
      (hj : tag=2 → j=0) (hbal : 3*j≤2*k+3) (hm : mass≤2*k+j+terminalSize tag+3*r) :
      NearSuffix w mass
        (A0 (pre [true,true] (P k (Ones j (terminalTail tag)))) (cons true (Z r w)))
  | pair (k j r tag : Nat) (hk : 3≤k) (hr : r≤1) (ht : tag≤1)
      (hbal : 3*j≤2*k+3) (hm : mass≤2*k+j+2+3*tag+3*r) :
      NearSuffix w mass
        (A0 (pre [true,true] (P k (Ones j (pairSuffix tag)))) (cons true (Z r w)))
  | extended (k r : Nat) (hk : 3≤k) (hr : r≤1) (hm : mass≤2*k+21+3*r) :
      NearSuffix w mass
        (A0 (pre [true,true] (P k (ZZ (Ones 4 (P 6 markTail))))) (cons true (Z r w)))

theorem nearSuffix_weaken {w : Tape} {a b : Nat} {c : Config}
    (h : a≤b) (hc : NearSuffix w b c) : NearSuffix w a c := by
  cases hc with
  | terminal k j r tag hk hr ht hj hbal hm => exact .terminal k j r tag hk hr ht hj hbal (by omega)
  | pair k j r tag hk hr ht hbal hm => exact .pair k j r tag hk hr ht hbal (by omega)
  | extended k r hk hr hm => exact .extended k r hk hr (by omega)

theorem c0_near_suffix_outcome (s a r mass : Nat) (w : Tape) (hr : r≤1)
    (hk : 3≤c0Base s+3*a)
    (hm : mass≤2*(c0Base s+3*a)+3*r+c0Size s) :
    NearSuffix w mass
      (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s))) (cons true (Z r w))) := by
  by_cases hs : s=2
  · subst s
    exact .terminal _ 0 r 2 hk hr (by omega) (by omega) (by omega) (by simp [terminalSize,c0Size] at hm ⊢; omega)
  · have ht : c0Tail s=markTail := by simp [c0Tail,hs,markTail] <;> rfl
    rw [ht]
    exact .terminal _ 0 r 1 hk hr (by omega) (by omega) (by omega) (by simp [terminalSize,c0Size,hs] at hm ⊢; omega)

theorem pair_near_suffix_outcome (tag s a r mass : Nat) (w : Tape)
    (htag : tag≤1) (hs : s≤2) (hr : r≤1)
    (hk : 3≤pairOutBase tag s+3*a)
    (hm : mass≤2*(pairOutBase tag s+3*a)+pairOutSize tag s+3*r) :
    NearSuffix w mass
      (A0 (pre [true,true] (P (pairOutBase tag s+3*a) (pairOutTail tag s))) (cons true (Z r w))) := by
  by_cases ht : tag=0
  · subst tag
    simp only [pairOutBase,pairOutSize,pairOutTail,ite_true,Nat.zero_add] at hk hm ⊢
    exact .terminal _ 0 r 2 hk hr (by omega) (by omega) (by omega) (by simpa [terminalSize] using hm)
  · by_cases h2 : s=2
    · simp only [pairOutBase,pairOutSize,pairOutTail,ht,h2,ite_false,ite_true] at hk hm ⊢
      exact .extended _ r hk hr hm
    · have hsize : pairOutSize tag s=3 := by simp [pairOutSize,ht,h2]
      have htail : pairOutTail tag s=markTail := by simp [pairOutTail,ht,h2]
      rw [hsize] at hm
      rw [htail]
      exact .terminal _ 0 r 1 hk hr (by omega) (by omega) (by omega) (by simpa [terminalSize] using hm)

theorem terminal_defect_near (k q p : Nat) (hk : 5≤k) (hp : p≤5) (w : Tape) :
    ∃ t c, 0<t ∧ run t (B1 (P k (ZZ (Ones p blank))) (K (Z q w))) = some c ∧
      NearSuffix w (2*k+3*q+p+3) c := by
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
    exact ⟨_,_,by omega,h,.terminal _ _ r 0 (by omega) hr (by omega) (by omega) (by omega)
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
      c0_near_suffix_outcome s a r _ w hr hlarge hgrowth⟩

theorem pair_defect_near (k q p tag : Nat) (hk : 5≤k) (hp : p≤5) (htag : tag≤1) (w : Tape) :
    ∃ t c, 0<t ∧ run t (B1 (P k (ZZ (Ones p (pairSuffix tag)))) (K (Z q w))) = some c ∧
      NearSuffix w (2*k+3*q+p+2+3*tag+3) c := by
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
    exact ⟨_,_,by omega,h,.pair _ _ r tag (by omega) hr htag (by omega) (by omega)⟩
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
      pair_near_suffix_outcome tag s a r _ w htag hs hr hlarge hgrowth⟩


theorem terminal_defect_near_zero (k q p : Nat) (hk : 7≤k) (hp : p≤4) (w : Tape) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p blank))) (cons false (Z q w)))=some c ∧
      NearSuffix w (2*k+3*q+p) c := by
  by_cases hq : q=0
  · subst q
    have h₁ := defect_general (k-2) 0 (Ones p blank) w
    rw [show k-2+2=k by omega] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near (k-2) 0 (p+1) (by omega) (by omega) w
    exact ⟨_,_,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
  · have hq' : q=q-1+1 := by omega
    obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near k (q-1) p (by omega) (by omega) w
    rw [hq']
    exact ⟨_,_,hn,h₂,nearSuffix_weaken (by omega) ho⟩

theorem pair_defect_near_zero (k q p tag : Nat) (hk : 7≤k) (hp : p≤4) (ht : tag≤1) (w : Tape) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p (pairSuffix tag)))) (cons false (Z q w)))=some c ∧
      NearSuffix w (2*k+3*q+p+2+3*tag) c := by
  by_cases hq : q=0
  · subst q
    have h₁ := defect_general (k-2) 0 (Ones p (pairSuffix tag)) w
    rw [show k-2+2=k by omega] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_near (k-2) 0 (p+1) tag (by omega) (by omega) ht w
    exact ⟨_,_,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
  · have hq' : q=q-1+1 := by omega
    obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_near k (q-1) p tag (by omega) (by omega) ht w
    rw [hq']
    exact ⟨_,_,hn,h₂,nearSuffix_weaken (by omega) ho⟩

theorem terminal_near_scan (k j v tag : Nat) (hk : 7≤k)
    (htag : tag≤2) (hj : tag=2 → j=0) (w : Tape) :
  ∃ n c, 0<n ∧ run n (terminalSuffixScan k j v tag w)=some c ∧
    NearSuffix w (2*k+j+3*v+terminalSize tag+1) c := by
  let q := j/3
  let s := j%3
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j (terminalTail tag)=J q (Ones s (terminalTail tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (terminalTail tag)) hjs).trans (rep_add [true] (3*q) s (terminalTail tag)).symm
  have hblank : ZZ blank=blank := by change cons false (cons false blank)=blank; simp only [terminal_one_blank0]
  have hz : Z q (Z v w)=Z (q+v) w := rep_add [true,false,true] q v w
  have ht : tag=0 ∨ tag=1 ∨ tag=2 := by omega
  rcases ht with rfl|rfl|rfl
  · rw [show terminalSize 0=0 by decide]
    have hc : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hc with h0|h1|h2
    · have h₁ := drain_iter k q blank (Z v w)
      rw [hz] at h₁
      have he : run ((6*k+9)*q) (terminalSuffixScan k j v 0 w)=
          some (B1 (P k (ZZ (Ones 0 blank))) (K (Z (q+v) w))) := by
        unfold terminalSuffixScan
        rw [hL,h0]
        simpa [terminalTail,Ones,rep,hblank] using h₁
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near k (q+v) 0 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain he h₂,nearSuffix_weaken (by omega) ho⟩
    · have he : terminalSuffixScan k j v 0 w=B1 (P k (J q (cons true blank))) (K (Z v w)) := by
        unfold terminalSuffixScan
        rw [hL,h1]
        rfl
      have h₁ := terminal_one_scan_suffix k q v (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near (k+1) (q+v+2) 2 (by omega) (by omega) w
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · have he : run ((6*k+9)*q) (terminalSuffixScan k j v 0 w)=
          some (B1 (P k (pre [true,true,false] blank)) (K (Z (q+v) w))) := by
        unfold terminalSuffixScan
        rw [hL,h2]
        have hl : Ones 2 (terminalTail 0)=pre [true,true,false] blank := by
          change cons true (cons true blank)=cons true (cons true (cons false blank))
          rw [terminal_one_blank0]
        rw [hl]
        have h := drain_iter k q (pre [true,true,false] blank) (Z v w)
        rw [hz] at h
        exact h
      have h₂ := scan_two_suffix k (q+v) (by omega) blank w
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_near (k-1) (q+v+1) 0 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,nearSuffix_weaken (by omega) ho⟩
  · rw [show terminalSize 1=3 by decide]
    have hc : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hc with h0|h1|h2
    · have he : run ((6*k+9)*q) (terminalSuffixScan k j v 1 w)=
          some (B1 (P k (ZZ (Ones 1 blank))) (K (Z (q+v) w))) := by
        unfold terminalSuffixScan
        rw [hL,h0]
        have h := drain_iter k q (ZZ (Ones 1 blank)) (Z v w)
        rw [hz] at h
        exact h
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near k (q+v) 1 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain he h₂,nearSuffix_weaken (by omega) ho⟩
    · have he : terminalSuffixScan k j v 1 w=B1 (P k (J q (Ones 1 markTail))) (K (Z v w)) := by
        unfold terminalSuffixScan
        rw [hL,h1]
        rfl
      have h₁ := marked_one_scan_suffix k q v (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_near (k-2) (q+v+1) 4 1 (by omega) (by omega) (by omega) w
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · have he : run ((6*k+9)*q) (terminalSuffixScan k j v 1 w)=
          some (B1 (P k (pre [true,true,false] (pairSuffix 0))) (K (Z (q+v) w))) := by
        unfold terminalSuffixScan
        rw [hL,h2]
        have h := drain_iter k q (pre [true,true,false] (pairSuffix 0)) (Z v w)
        rw [hz] at h
        exact h
      have h₂ := scan_two_suffix k (q+v) (by omega) (pairSuffix 0) w
      obtain ⟨n,c,hn,h₃,ho⟩ := pair_defect_near (k-1) (q+v+1) 0 0 (by omega) (by omega) (by omega) w
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,nearSuffix_weaken (by omega) ho⟩
  · have hj0 := hj rfl
    rw [hj0,show terminalSize 2=11 by decide]
    obtain ⟨n,c,hn,h,ho⟩ := pair_defect_near k v 4 1 (by omega) (by omega) (by omega) w
    exact ⟨n,c,hn,h,nearSuffix_weaken (by omega) ho⟩

theorem terminal_near_zero_scan (k j tag : Nat) (hk : 7≤k) (ht : tag≤2)
    (hj : tag=2 → j=0) (w : Tape) :
    ∃ n c, 0<n ∧ run n (B1 (P k (Ones j (terminalTail tag))) (cons false w))=some c ∧
      NearSuffix w (2*k+j+terminalSize tag-2) c := by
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
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near_zero k q 0 hk (by omega) w
      rw [show ZZ (Ones 0 blank)=blank from hblank] at h₂
      exact ⟨_,_,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · rw [h1]
      have h₁ := terminal_one_scan_zero k q (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near (k+1) (q+1) 2 (by omega) (by omega) w
      exact ⟨_,_,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · rw [h2]
      have htwo : Ones 2 blank=pre [true,true,false] blank := by
        change cons true (cons true blank)=cons true (cons true (cons false blank))
        rw [terminal_one_blank0]
      rw [htwo]
      have h₁ := zero_drain k q (pre [true,true,false] blank) w
      have h₂ := two_general (k-1) 0 blank (Z q w)
      simp only [Nat.add_zero] at h₂
      rw [show k-1+1=k by omega,show Z 1 (Z q w)=Z (q+1) w from (rep_add [true,false,true] 1 q w).trans (congrArg (fun n => Z n w) (by omega))] at h₂
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_near (k-1) q 0 (by omega) (by omega) w
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,nearSuffix_weaken (by omega) ho⟩
  · rw [show terminalTail 1=markTail by rfl] at hL ⊢
    rw [show terminalSize 1=3 by rfl]
    rw [hL]
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h0|h1|h2
    · rw [h0]
      have h₁ := zero_drain k q markTail w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near_zero k q 1 hk (by omega) w
      exact ⟨_,_,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · rw [h1]
      have h₁ := marked_one_scan_zero k q (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_near (k-2) q 4 1 (by omega) (by omega) (by omega) w
      exact ⟨_,_,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · rw [h2]
      have he : Ones 2 markTail=pre [true,true,false] (pairSuffix 0) := rfl
      rw [he]
      have h₁ := zero_drain k q (pre [true,true,false] (pairSuffix 0)) w
      have h₂ := two_general (k-1) 0 (pairSuffix 0) (Z q w)
      simp only [Nat.add_zero] at h₂
      rw [show k-1+1=k by omega,show Z 1 (Z q w)=Z (q+1) w from (rep_add [true,false,true] 1 q w).trans (congrArg (fun n => Z n w) (by omega))] at h₂
      obtain ⟨n,c,hn,h₃,ho⟩ := pair_defect_near (k-1) q 0 0 (by omega) (by omega) (by omega) w
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,nearSuffix_weaken (by omega) ho⟩
  · have hj0 := hj rfl
    rw [hj0,show terminalSize 2=11 by rfl]
    obtain ⟨n,c,hn,h,ho⟩ := pair_defect_near_zero k 0 4 1 hk (by omega) (by omega) w
    exact ⟨_,_,hn,h,nearSuffix_weaken (by omega) ho⟩

theorem marked_defect_near (k q p : Nat) (hk : 6≤k) (hP : p≤5) (w : Tape) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p markTail))) (K (Z q w)))=some c ∧
      NearSuffix w (2*k+3*q+p+6) c := by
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
    exact ⟨_,_,by omega,h,.terminal _ _ r 1 (by omega) hr (by omega) (by omega) (by omega)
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
    exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.terminal _ 0 r _ hlarge hr ht (by omega) (by omega) hm⟩

theorem pair_near_even_residue (k j v tag : Nat) (hk : 7≤k) (ht : tag≤1)
    (hj : j%3≠1) (w : Tape) :
    ∃ n c, 0<n ∧ run n (B1 (P k (Ones j (pairSuffix tag))) (K (Z v w)))=some c ∧
      NearSuffix w (2*k+j+2+3*tag+3*v+1) c := by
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
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near (k+1) (q+v) 0 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
    · have hmk : l=ZZ (Ones 1 blank) := by dsimp [l]; rw [if_neg htag]; rfl
      rw [hmk] at h₁ ⊢
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_near (k+1) (q+v) 1 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain h₁ h₂,nearSuffix_weaken (by omega) ho⟩
  · have hl : Ones 2 (pairSuffix tag)=pre [true,true,false] (Ones 1 l) := by rw [htail]; rfl
    have h₁ := drain_iter k q (Ones 2 (pairSuffix tag)) (Z v w)
    rw [hz,hl] at h₁
    rw [hL,h2,hl]
    have h₂ := scan_two_suffix k (q+v) (by omega) (Ones 1 l) w
    by_cases htag : tag=0
    · have hbl : l=blank := by simp [l,htag]
      rw [hbl] at h₁ h₂ ⊢
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_near (k-1) (q+v+1) 1 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,nearSuffix_weaken (by omega) ho⟩
    · have hmk : l=markTail := by simp [l,htag]
      rw [hmk] at h₁ h₂ ⊢
      obtain ⟨n,c,hn,h₃,ho⟩ := marked_defect_near (k-1) (q+v+1) 1 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,nearSuffix_weaken (by omega) ho⟩

/-- The extra three units of separator slack are removed by absorbing
    two or more right triples. This restores the original strong grammar. -/
theorem near_suffix_absorb_blank {z mass : Nat} {c : Config} (hz : 2≤z)
    (h : NearSuffix (Z z blank) mass c) :
    ∃ n e, run n c=some e ∧ BalancedSection (mass+3*z) e := by
  cases h with
  | terminal k j r tag hk hr ht hj hb hm =>
    have hrun := absorb_triples k r z (Ones j (terminalTail tag)) blank
    have htag : tag=0 ∨ tag=1 ∨ tag=2 := by omega
    rcases htag with h0|h1|h2
    · subst tag
      rw [show terminalSize 0=0 by rfl] at hm
      exact ⟨_,_,hrun,.single _ j _ 0 (by omega) (by omega) (by omega) (by omega)⟩
    · subst tag
      rw [show terminalSize 1=3 by rfl] at hm
      exact ⟨_,_,hrun,.single _ j _ 1 (by omega) (by omega) (by omega) (by omega)⟩
    · subst tag
      have hj' := hj rfl
      subst j
      rw [show terminalSize 2=11 by rfl] at hm
      exact ⟨_,_,hrun,.extended _ _ 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  | pair k j r tag hk hr ht hb hm =>
    exact ⟨_,_,absorb_triples k r z (Ones j (pairSuffix tag)) blank,
      .pair _ j _ tag (by omega) ht (by omega) (by omega)⟩
  | extended k r hk hr hm =>
    exact ⟨_,_,absorb_triples k r z (ZZ (Ones 4 (P 6 markTail))) blank,
      .extended _ _ 6 1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem near_plain_frame_balanced (b u z tag : Nat) (hb : 7≤b)
    (hz : 2≤z) (ht : tag≤2) (hu : tag=2 → u=0) :
    ∃ n c, 0<n ∧ run n (payloadFrame b u z 0 tag)=some c ∧
      BalancedSection (2*b+u+terminalSize tag-2+3*z) c := by
  obtain ⟨n,d,hn,h₁,ho⟩ := terminal_near_zero_scan b u tag hb ht hu (Z z blank)
  obtain ⟨m,c,h₂,hc⟩ := near_suffix_absorb_blank hz ho
  exact ⟨_,_,by omega,chain h₁ h₂,hc⟩

#print axioms terminal_near_scan
#print axioms terminal_near_zero_scan
#print axioms pair_near_even_residue
#print axioms near_plain_frame_balanced
end H215
