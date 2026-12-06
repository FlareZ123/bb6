import H215RootExact
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] run

/-- Strengthened section grammar: unary runs are balanced against the
leading alternating block. Bounded inner defects are explicit. -/
inductive BalancedSection (mass : Nat) : Config → Prop
  | single (k j r tag : Nat) (hr : r≤1) (ht : tag≤1)
      (hb : 3*j≤2*k) (hm : mass≤2*k+j+3*tag+3*r) :
      BalancedSection mass (terminalSection k j r tag)
  | pair (k j r tag : Nat) (hr : r≤1) (ht : tag≤1)
      (hb : 3*j≤2*k) (hm : mass≤2*k+j+2+3*tag+3*r) :
      BalancedSection mass (A0 (pre [true,true] (P k (Ones j (pairSuffix tag)))) (cons true (Z r blank)))
  | extended (k r b tag : Nat) (hr : r≤1) (hb : 1≤b) (hB : b≤6)
      (ht : tag≤1) (hm : mass≤2*k+6+2*b+3*tag+3*r) :
      BalancedSection mass (A0 (pre [true,true] (P k (ZZ (Ones 4 (P b (terminalTail tag)))))) (cons true (Z r blank)))

theorem balanced_weaken {m n : Nat} {c : Config} (h : m≤n)
    (hc : BalancedSection n c) : BalancedSection m c := by
  cases hc with
  | single k j r tag hr ht hb hm => exact .single k j r tag hr ht hb (by omega)
  | pair k j r tag hr ht hb hm => exact .pair k j r tag hr ht hb (by omega)
  | extended k r b tag hr hb hB ht hm => exact .extended k r b tag hr hb hB ht (by omega)

/-- Tail kinds 0,1 are bare/marked terminals, 2,3 are bare/marked pairs. -/
def compactTail (kind : Nat) : Tape :=
  if kind≤1 then terminalTail kind else pairSuffix (kind-2)
def compactSize (kind : Nat) : Nat :=
  if kind≤1 then 3*kind else 2+3*(kind-2)

theorem compact_even_balanced (d q p rho a r kind : Nat)
    (hd : 3≤d) (hp : p≤4) (hrho : rho≤1) (hr : r≤1) (ht : kind≤3)
    (ha : d+q+rho=2*a+r) :
    BalancedSection (4*d+3*q+p+3*rho+compactSize kind+3)
      (A0 (pre [true,true] (P (3*a+3) (Ones (d-3+rho+p) (compactTail kind))))
        (cons true (Z r blank))) := by
  have hb : 3*(d-3+rho+p)≤2*(3*a+3) := by omega
  by_cases hk : kind≤1
  · simp only [compactTail,compactSize,ite_eq_left hk]
    exact .single _ _ r kind hr hk hb (by omega)
  · simp only [compactTail,compactSize,ite_eq_right hk]
    exact .pair _ _ r (kind-2) hr (by omega) hb (by omega)

/-- Every ordinary/residual defect with at least twelve leading pairs
and up to four unary cells returns to the strengthened grammar. -/
theorem balanced_compact_defect (k q p rho kind : Nat)
    (hk : 12≤k) (hp : p≤4) (hrho : rho≤1) (ht : kind≤3) :
    ∃ n c, 0<n ∧ run n
      (B1 (P k (ZZ (Ones p (compactTail kind)))) (V (2*rho) (cons false (Z (q+1) blank))))=some c ∧
      BalancedSection (2*k+3*q+p+3*rho+compactSize kind+3) c := by
  let d := k/2
  have hd : 6≤d := by dsimp [d]; omega
  by_cases hpar : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    let a := (d+q+rho)/2
    let r := (d+q+rho)%2
    have ha : d+q+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h := even_defect_uniform d q p rho a r (by omega) hrho ha (compactTail kind)
    have hpos : 0<evenDefectClock d rho a := by unfold evenDefectClock; split <;> omega
    rw [←hkd] at h
    exact ⟨_,_,hpos,h,balanced_weaken (by omega) (compact_even_balanced d q p rho a r kind (by omega) hp hrho hr ht ha)⟩
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p+rho)/3
    let s := (d+2+p+rho)%3
    let z := e+d+q+2+rho
    have he : d+2+p+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hbudget : 2*k+3*q+p+3*rho+3+3+rho=3*z+s := by dsimp [z]; omega
    have h₁ := odd_defect_uniform d q p rho e s hrho he (compactTail kind)
    rw [←hkd,show e+d+q+2+rho=z by rfl] at h₁
    have hpos : 0<oddDefectClock d rho e := by unfold oddDefectClock; split <;> omega
    have hkind : kind=0 ∨ kind=1 ∨ kind=2 ∨ kind=3 := by omega
    rcases hkind with rfl|rfl|rfl|rfl
    · let a := (z-c0Eat s)/2
      let r := (z-c0Eat s)%2
      have hce : c0Eat s≤2 := by unfold c0Eat; split <;> omega
      have hz : z=c0Eat s+2*a+r := by dsimp [a,r]; omega
      have hr : r≤1 := by dsimp [r]; omega
      have h₂ := c0_exit s a r hs
      rw [←hz] at h₂
      change run _ _=some (C0 (Ones s blank) (Z z blank)) at h₁
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      by_cases h2 : s=2
      · have hz' : z=2+2*a+r := by simpa [c0Eat,h2] using hz
        have hm : 2*k+3*q+p+3*rho+compactSize 0+3≤2*(3*a)+6+2*1+3*1+3*r := by
          simp only [show compactSize 0=0 by rfl]
          omega
        rw [h2,show c0Base 2=0 by rfl,Nat.zero_add]
        exact .extended (3*a) r 1 1 hr (by omega) (by omega) (by omega) hm
      · have hz' : z=1+2*a+r := by simpa [c0Eat,h2] using hz
        have ht : c0Tail s=markTail := by
          rw [c0Tail,ite_eq_right h2]
          rfl
        have hb : c0Base s=1 := by simp [c0Base,h2]
        rw [ht,hb]
        have hm : 2*k+3*q+p+3*rho+compactSize 0+3≤2*(1+3*a)+0+3*1+3*r := by
          simp only [show compactSize 0=0 by rfl]; omega
        exact .single (1+3*a) 0 r 1 hr (by omega) (by omega) hm
    · let a := (z-1)/2
      let r := (z-1)%2
      have ha : z-1=2*a+r := by dsimp [a,r]; omega
      have hr : r≤1 := by dsimp [r]; omega
      change run _ _=some (C0 (Ones s markTail) (Z z blank)) at h₁
      have h₂ := c0_terminal_mark_return s z a r hs (by omega) ha
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      have hh : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hh with h0|h1|h2
      · rw [h0,show markedExitBase 0=0 by rfl,Nat.zero_add]
        have hm : 2*k+3*q+p+3*rho+compactSize 1+3≤2*(3*a)+6+2*1+3*1+3*r := by
          simp only [show compactSize 1=3 by rfl]; omega
        exact .extended (3*a) r 1 1 hr (by omega) (by omega) (by omega) hm
      · rw [h1]
        have hm : 2*k+3*q+p+3*rho+compactSize 1+3≤2*(6+3*a)+0+3*1+3*r := by
          simp only [show compactSize 1=3 by rfl]; omega
        exact .single (6+3*a) 0 r 1 hr (by omega) (by omega) hm
      · rw [h2]
        have hm : 2*k+3*q+p+3*rho+compactSize 1+3≤2*(4+3*a)+0+3*1+3*r := by
          simp only [show compactSize 1=3 by rfl]; omega
        exact .single (4+3*a) 0 r 1 hr (by omega) (by omega) hm
    · let a := (z-3+pairEmit 0 s)/2
      let r := (z-3+pairEmit 0 s)%2
      have ha : z-3+pairEmit 0 s=2*a+r := by dsimp [a,r]; omega
      have hr : r≤1 := by dsimp [r]; omega
      change run _ _=some (C0 (Ones s (pairSuffix 0)) (Z z blank)) at h₁
      have h₂ := pair_return 0 s z a r (by omega) hs (by omega) ha
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      have hb : pairOutBase 0 s=0 := rfl
      have ht : pairOutTail 0 s=c0Tail 2 := rfl
      rw [hb,ht,Nat.zero_add]
      have hm : 2*k+3*q+p+3*rho+compactSize 2+3≤2*(3*a)+6+2*1+3*1+3*r := by
        simp only [show compactSize 2=2 by rfl]
        have hh : s=0 ∨ s=1 ∨ s=2 := by omega
        rcases hh with h0|h1|h2
        · have ha' : z-3+1=2*a+r := by simpa [pairEmit,h0] using ha
          omega
        · have ha' : z-3+2=2*a+r := by simpa [pairEmit,h1] using ha
          omega
        · have ha' : z-3+1=2*a+r := by simpa [pairEmit,h2] using ha
          omega
      exact .extended (3*a) r 1 1 hr (by omega) (by omega) (by omega) hm
    · let a := (z-3+pairEmit 1 s)/2
      let r := (z-3+pairEmit 1 s)%2
      have ha : z-3+pairEmit 1 s=2*a+r := by dsimp [a,r]; omega
      have hr : r≤1 := by dsimp [r]; omega
      change run _ _=some (C0 (Ones s (pairSuffix 1)) (Z z blank)) at h₁
      have h₂ := pair_return 1 s z a r (by omega) hs (by omega) ha
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      have hh : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hh with h0|h1|h2
      · have ha' : z-3+2=2*a+r := by simpa [pairEmit,h0] using ha
        rw [h0]
        have hm : 2*k+3*q+p+3*rho+compactSize 3+3≤2*(4+3*a)+0+3*1+3*r := by
          simp only [show compactSize 3=5 by rfl]; omega
        exact .single (4+3*a) 0 r 1 hr (by omega) (by omega) hm
      · have ha' : z-3+4=2*a+r := by simpa [pairEmit,h1] using ha
        rw [h1]
        have hm : 2*k+3*q+p+3*rho+compactSize 3+3≤2*(1+3*a)+0+3*1+3*r := by
          simp only [show compactSize 3=5 by rfl]; omega
        exact .single (1+3*a) 0 r 1 hr (by omega) (by omega) hm
      · have ha' : z-3+1=2*a+r := by simpa [pairEmit,h2] using ha
        rw [h2,show pairOutBase 1 2=0 by rfl,Nat.zero_add]
        have hm : 2*k+3*q+p+3*rho+compactSize 3+3≤2*(3*a)+6+2*6+3*1+3*r := by
          simp only [show compactSize 3=5 by rfl]; omega
        exact .extended (3*a) r 6 1 hr (by omega) (by omega) (by omega) hm

#print axioms balanced_compact_defect
/-- Terminal scans preserve the strengthened grammar, even with an
arbitrary accumulated right triple count. No balance assumption on the
input unary block is needed. -/
theorem balanced_terminal_scan (k j v rho tag : Nat)
    (hk : 14≤k) (hrho : rho≤1) (htag : tag≤2) (hj : tag=2 → j=0) :
  ∃ n c, 0<n ∧ run n (terminalScanR k j v rho tag)=some c ∧
    BalancedSection (2*k+j+3*v+3*rho+terminalSize tag+1) c := by
  let q := j/3
  let s := j%3
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j (terminalTail tag)=J q (Ones s (terminalTail tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (terminalTail tag)) hjs).trans (rep_add [true] (3*q) s (terminalTail tag)).symm
  have hblank : ZZ blank=blank := by change cons false (cons false blank)=blank; simp only [terminal_one_blank0]
  have ht : tag=0 ∨ tag=1 ∨ tag=2 := by omega
  rcases ht with rfl|rfl|rfl
  · rw [show terminalSize 0=0 by rfl]
    have hc : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hc with h0|h1|h2
    · have h₁ := scan_drain k q v rho blank
      have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 0)=some (B1 (P k (ZZ (Ones 0 blank))) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h0]
        simpa [terminalTail,Ones,rep,hblank] using h₁
      obtain ⟨n,c,hn,h₂,ho⟩ := balanced_compact_defect k (q+v) 0 rho 0 (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain he h₂,balanced_weaken (by rw [show compactSize 0=0 by rfl]; omega) ho⟩
    · have he : terminalScanR k j v rho 0=B1 (P k (J q (cons true blank))) (scanRight v rho) := by
        unfold terminalScanR
        rw [hL,h1]
        rfl
      have h₁ := terminal_one_scan k q (2*rho) v (by omega)
      obtain ⟨n,c,hn,h₂,ho⟩ := balanced_compact_defect (k+2*rho+1) (q+v+2) 2 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,balanced_weaken (by rw [show compactSize 0=0 by rfl]; omega) ho⟩
    · have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 0)=some (B1 (P k (pre [true,true,false] blank)) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h2]
        have hl : Ones 2 (terminalTail 0)=pre [true,true,false] blank := by
          change cons true (cons true blank)=cons true (cons true (cons false blank))
          rw [terminal_one_blank0]
        rw [hl]
        exact scan_drain k q v rho _
      have h₂ := scan_two k (q+v) rho (by omega) blank
      obtain ⟨n,c,hn,h₃,ho⟩ := balanced_compact_defect (k-1) (q+v+1) 0 rho 0 (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,balanced_weaken (by rw [show compactSize 0=0 by rfl]; omega) ho⟩
  · rw [show terminalSize 1=3 by rfl]
    have hc : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hc with h0|h1|h2
    · have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 1)=some (B1 (P k (ZZ (Ones 1 blank))) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h0]
        exact scan_drain k q v rho _
      obtain ⟨n,c,hn,h₂,ho⟩ := balanced_compact_defect k (q+v) 1 rho 0 (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain he h₂,balanced_weaken (by rw [show compactSize 0=0 by rfl]; omega) ho⟩
    · have he : terminalScanR k j v rho 1=B1 (P k (J q (Ones 1 markTail))) (scanRight v rho) := by
        unfold terminalScanR
        rw [hL,h1]
        rfl
      have h₁ := marked_one_scan_v k q v rho (by omega)
      obtain ⟨n,c,hn,h₂,ho⟩ := balanced_compact_defect (k+2*rho-2) (q+v+1) 4 0 3 (by omega) (by omega) (by omega) (by omega)
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,balanced_weaken (by rw [show compactSize 3=5 by rfl]; omega) ho⟩
    · have he : run ((6*(k+2*rho)+9)*q) (terminalScanR k j v rho 1)=some (B1 (P k (pre [true,true,false] (pairSuffix 0))) (scanRight (q+v) rho)) := by
        unfold terminalScanR
        rw [hL,h2]
        exact scan_drain k q v rho _
      have h₂ := scan_two k (q+v) rho (by omega) (pairSuffix 0)
      obtain ⟨n,c,hn,h₃,ho⟩ := balanced_compact_defect (k-1) (q+v+1) 0 rho 2 (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,balanced_weaken (by rw [show compactSize 2=2 by rfl]; omega) ho⟩
  · have hj0 := hj rfl
    rw [hj0]
    rw [show terminalSize 2=11 by rfl]
    obtain ⟨n,c,hn,h,ho⟩ := balanced_compact_defect k v 4 rho 3 (by omega) (by omega) hrho (by omega)
    exact ⟨n,c,hn,h,balanced_weaken (by rw [show compactSize 3=5 by rfl]; omega) ho⟩

theorem balanced_terminal_section (k j rho tag : Nat)
    (hk : 14≤k) (hrho : rho≤1) (htag : tag≤2) (hj : tag=2 → j=0) :
    ∃ n c, 0<n ∧ run n (terminalSection k j rho tag)=some c ∧
      BalancedSection (2*k+j+3*rho+terminalSize tag+1) c := by
  have h₁ := terminal_entry_uniform rho hrho (P k (Ones j (terminalTail tag)))
  obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan k j 0 rho tag hk hrho htag hj
  exact ⟨_,c,by omega,chain h₁ h₂,balanced_weaken (by omega) ho⟩

#print axioms balanced_terminal_scan
#print axioms balanced_terminal_section

/-- Pair returns with unary separator residue zero/two, and the
unmarked residue-one pair. -/
theorem balanced_pair_noncritical (k j rho tag : Nat)
    (hk : 14≤k) (hrho : rho≤1) (htag : tag≤1) (hn : tag=1 → j%3≠1) :
    ∃ n c, 0<n ∧ run n (pairSection k j rho tag)=some c ∧
      BalancedSection (2*k+j+2+3*tag+3*rho+1) c := by
  let q := j/3
  let s := j%3
  let l := if tag=0 then blank else markTail
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j (pairSuffix tag)=J q (Ones s (pairSuffix tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (pairSuffix tag)) hjs).trans (rep_add [true] (3*q) s (pairSuffix tag)).symm
  have htail : pairSuffix tag=P 1 l := rfl
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with h0|h1|h2
  · have h₁ := terminal_drain_uniform k q rho hrho (pairSuffix tag)
    rw [htail,Padd] at h₁
    have hl : l=terminalTail tag := by
      have hh : tag=0 ∨ tag=1 := by omega
      rcases hh with hh|hh <;> simp [l,terminalTail,hh]
    have he : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (pairSection k j rho tag)=
        some (terminalScanR (k+1) 0 q rho tag) := by
      unfold pairSection terminalScanR
      rw [hL,h0]
      rw [←htail] at h₁
      rw [←hl]
      exact h₁
    obtain ⟨n,c,hn',h₂,ho⟩ := balanced_terminal_scan (k+1) 0 q rho tag (by omega) hrho (by omega) (by omega)
    have hsize : terminalSize tag=3*tag := by
      have hh : tag=0 ∨ tag=1 := by omega
      rcases hh with hh|hh <;> simp [terminalSize,hh]
    exact ⟨_,c,by omega,chain he h₂,balanced_weaken (by omega) ho⟩
  · have ht : tag=0 := by
      by_cases ht0 : tag=0
      · exact ht0
      · have ht1 : tag=1 := by omega
        exact False.elim (hn ht1 h1)
    subst tag
    have he : run (terminalEntryCost rho) (pairSection k j rho 0)=
        some (B1 (P k (J q (pre [true,false,true] blank))) (V (2*rho) (cons false (Z 1 blank)))) := by
      unfold pairSection
      rw [hL,h1]
      exact terminal_entry_uniform rho hrho (P k (J q (pre [true,false,true] blank)))
    have h₂ := one_block k q (2*rho) blank (Z 1 blank)
    change run ((6*(k+2*rho)+9)*q+2*k+3) _ =
      some (B1 blank (cons false (V (k+2*rho+1) (cons false (Z q (Z 1 blank)))))) at h₂
    have hz : Z q (Z 1 blank)=Z 1 (Z q blank) := by
      exact (rep_add [true,false,true] q 1 blank).trans ((congrArg (fun n => Z n blank) (by omega : q+1=1+q)).trans (rep_add [true,false,true] 1 q blank).symm)
    rw [hz] at h₂
    have h₃ := terminal_one_bridge (k+2*rho-2) (Z q blank)
    rw [show k+2*rho-2+3=k+2*rho+1 by omega] at h₃
    have hz₂ : Z 2 (Z q blank)=Z (q+2) blank := by
      exact (rep_add [true,false,true] 2 q blank).trans (congrArg (fun n => Z n blank) (by omega))
    rw [hz₂] at h₃
    obtain ⟨n,c,hn',h₄,ho⟩ := balanced_compact_defect (k+2*rho+1) (q+2) 2 0 0 (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain (chain he h₂) h₃) h₄,balanced_weaken (by rw [show compactSize 0=0 by rfl]; omega) ho⟩
  · have he : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (pairSection k j rho tag)=
        some (B1 (P k (pre [true,true,false] (Ones 1 l))) (scanRight q rho)) := by
      unfold pairSection
      rw [hL,h2,htail]
      exact terminal_drain_uniform k q rho hrho (pre [true,true,false] (Ones 1 l))
    have h₂ := scan_two k q rho (by omega) (Ones 1 l)
    have hl : l=compactTail tag := by
      have hh : tag=0 ∨ tag=1 := by omega
      rcases hh with hh|hh <;> simp [l,compactTail,terminalTail,hh]
    rw [hl] at he h₂
    obtain ⟨n,c,hn',h₃,ho⟩ := balanced_compact_defect (k-1) (q+1) 1 rho tag (by omega) (by omega) hrho (by omega)
    have hsize : compactSize tag=3*tag := by simp [compactSize,htag]
    exact ⟨_,c,by omega,chain (chain he h₂) h₃,balanced_weaken (by omega) ho⟩

/-- Bounded inner defect with one pair: both terminal markers. -/
theorem balanced_one_defect (k rho tag : Nat) (hk : 14≤k)
    (hrho : rho≤1) (ht : tag≤1) :
    ∃ n c, 0<n ∧
      run n (A0 (pre [true,true] (P k (ZZ (Ones 4 (P 1 (terminalTail tag)))))) (cons true (Z rho blank)))=some c ∧
      BalancedSection (2*k+8+3*tag+3*rho+1) c := by
  have htail : P 1 (terminalTail tag)=compactTail (tag+2) := by
    have hh : tag=0 ∨ tag=1 := by omega
    rcases hh with rfl|rfl <;> rfl
  rw [htail]
  have h₁ := terminal_entry_uniform rho hrho (P k (ZZ (Ones 4 (compactTail (tag+2)))))
  obtain ⟨n,c,hn,h₂,ho⟩ := balanced_compact_defect k 0 4 rho (tag+2) (by omega) (by omega) hrho (by omega)
  have hsize : compactSize (tag+2)=2+3*tag := by
    unfold compactSize
    rw [ite_eq_right (by omega)]
    omega
  exact ⟨_,c,by omega,chain h₁ h₂,balanced_weaken (by omega) ho⟩

/-- All but the critical marked pair and the larger bounded inner defects
have positive returns preserving balance and increasing nominal mass. -/
theorem balanced_noncritical_return {mass : Nat} {c : Config}
    (hm : 64≤mass) (hc : BalancedSection mass c)
    (hpair : ∀ k j r, c=pairSection k j r 1 → j%3≠1)
    (hdefect : ∀ k r b tag, c=A0 (pre [true,true] (P k (ZZ (Ones 4 (P b (terminalTail tag)))))) (cons true (Z r blank)) → 1≤b → b≤6 → tag≤1 → b=1) :
    ∃ n e, 0<n ∧ run n c=some e ∧ BalancedSection (mass+1) e := by
  cases hc with
  | single k j r tag hr ht hb hmass =>
    obtain ⟨n,e,hn,h,ho⟩ := balanced_terminal_section k j r tag (by omega) hr (by omega) (by omega)
    have hsize : terminalSize tag=3*tag := by
      have hh : tag=0 ∨ tag=1 := by omega
      rcases hh with hh|hh <;> simp [terminalSize,hh]
    exact ⟨n,e,hn,h,balanced_weaken (by omega) ho⟩
  | pair k j r tag hr ht hb hmass =>
    have hnc : tag=1 → j%3≠1 := by intro h; subst tag; exact hpair k j r rfl
    obtain ⟨n,e,hn,h,ho⟩ := balanced_pair_noncritical k j r tag (by omega) hr ht hnc
    exact ⟨n,e,hn,h,balanced_weaken (by omega) ho⟩
  | extended k r b tag hr hb hB ht hmass =>
    have he := hdefect k r b tag rfl hb hB ht
    subst b
    obtain ⟨n,e,hn,h,ho⟩ := balanced_one_defect k r tag (by omega) hr ht
    exact ⟨n,e,hn,h,balanced_weaken (by omega) ho⟩

#print axioms balanced_pair_noncritical
#print axioms balanced_one_defect
#print axioms balanced_noncritical_return

end H215
