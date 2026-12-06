import H215BoundedInner
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] run

theorem shortDefectOutcome_weaken {m n : Nat} {c : Config} (h : m≤n)
    (hc : ShortDefectOutcome n c) : ShortDefectOutcome m c := by
  cases hc with
  | balanced hbal => exact .balanced (balanced_weaken h hbal)
  | wide k j r b tag hr hb hB ht hbal hm => exact .wide k j r b tag hr hb hB ht hbal (by omega)
  | long k r hr hm => exact .long k r hr (by omega)
  | nested k r hr hm => exact .nested k r hr (by omega)

theorem bounded_inner_scan (k q p rho b tag : Nat)
    (hk : 12≤k) (hp : p≤4) (hrho : rho≤1)
    (hb : 2≤b) (hB : b≤7) (ht : tag≤1) :
    ∃ n c, 0<n ∧
      run n (B1 (P k (ZZ (Ones p (P b (terminalTail tag)))))
        (scanRight q rho))=some c ∧
      ShortDefectOutcome (2*k+3*q+p+3*rho+2*b+3*tag+2) c := by
  let l := P b (terminalTail tag)
  let d := k/2
  have hd : 6≤d := by dsimp [d]; omega
  by_cases hpar : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    let a := (d+q+rho)/2
    let r := (d+q+rho)%2
    have ha : d+q+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h := even_defect_uniform d q p rho a r (by omega) hrho ha l
    rw [←hkd] at h
    have hn : 0<evenDefectClock d rho a := by unfold evenDefectClock; split <;> omega
    exact ⟨_,_,hn,h,.wide _ _ r b tag hr hb hB ht (by omega) (by omega)⟩
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p+rho)/3
    let s := (d+2+p+rho)%3
    let z := e+d+q+2+rho
    have he : d+2+p+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : 2≤z := by dsimp [z]; omega
    have hm : 2*k+3*q+p+3*rho+2*b+3*tag+2+4≤2*b+3*tag+s+3*z := by dsimp [z]; omega
    have h₁ := odd_defect_uniform d q p rho e s hrho he l
    rw [←hkd,show e+d+q+2+rho=z by rfl] at h₁
    have hn : 0<oddDefectClock d rho e := by unfold oddDefectClock; split <;> omega
    have h₂ := short_c0_return b tag s z hb hB ht hs hz blank
    exact ⟨_,_,by omega,chain h₁ h₂,short_c0_shape _ b tag s z hb hB ht hs hz hm⟩

/-- All wide pairs with separator residue 0 or 2 return to the enlarged
    grammar. No bound on the separator or leading block is used. -/
theorem wide_noncritical_return (k j rho b tag : Nat)
    (hk : 14≤k) (hrho : rho≤1) (hb : 2≤b) (hB : b≤7)
    (ht : tag≤1) (hj : j%3≠1) :
    ∃ n c, 0<n ∧
      run n (A0 (pre [true,true] (P k (Ones j (P b (terminalTail tag)))))
        (cons true (Z rho blank)))=some c ∧
      ShortDefectOutcome (2*k+j+2*b+3*tag+3*rho) c := by
  let q := j/3
  let s := j%3
  let l := P b (terminalTail tag)
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hL : Ones j l=J q (Ones s l) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n l) hjs).trans (rep_add [true] (3*q) s l).symm
  have hc : s=0 ∨ s=2 := by dsimp [s]; omega
  change ∃ n c, 0<n ∧ run n (A0 (pre [true,true] (P k (Ones j l))) (cons true (Z rho blank)))=some c ∧ _
  rw [hL]
  rcases hc with h0|h2
  · rw [h0]
    change ∃ n c, 0<n ∧ run n (A0 (pre [true,true] (P k (J q l))) (cons true (Z rho blank)))=some c ∧ _
    have h₁ := terminal_drain_uniform k q rho hrho l
    have hp : P k l = P (k+b) (terminalTail tag) := rep_add [false,true] k b _
    rw [hp] at h₁
    obtain ⟨n,c,hn,h₂,ho⟩ := balanced_terminal_scan (k+b) 0 q rho tag (by omega) hrho (by omega) (by omega)
    have hsize : terminalSize tag=3*tag := by
      have h : tag=0 ∨ tag=1 := by omega
      rcases h with rfl|rfl <;> rfl
    rw [hsize] at ho
    exact ⟨_,c,by omega,chain h₁ h₂,.balanced (balanced_weaken (by omega) ho)⟩
  · rw [h2]
    let l' := P (b-1) (terminalTail tag)
    have hl : Ones 2 l = pre [true,true,false] (Ones 1 l') := by
      have hl' : l=P 1 l' := by
        dsimp [l,l']
        rw [show P 1 (P (b-1) (terminalTail tag))=P (1+(b-1)) (terminalTail tag) from rep_add [false,true] 1 (b-1) _]
        congr 1; omega
      rw [hl']
      rfl
    rw [hl]
    have h₁ := terminal_drain_uniform k q rho hrho (pre [true,true,false] (Ones 1 l'))
    have h₂ := scan_two k q rho (by omega) (Ones 1 l')
    by_cases hsmall : b=2
    · have htail : l'=compactTail (tag+2) := by
        have h : tag=0 ∨ tag=1 := by omega
        rcases h with rfl|rfl <;> subst b <;> rfl
      have hsize : compactSize (tag+2)=2+3*tag := by
        have h : tag=0 ∨ tag=1 := by omega
        rcases h with rfl|rfl <;> rfl
      rw [htail] at h₁ h₂ ⊢
      obtain ⟨n,c,hn,h₃,ho⟩ := balanced_compact_defect (k-1) (q+1) 1 rho (tag+2) (by omega) (by omega) hrho (by omega)
      rw [hsize] at ho
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,.balanced (balanced_weaken (by omega) ho)⟩
    · obtain ⟨n,c,hn,h₃,ho⟩ := bounded_inner_scan (k-1) (q+1) 1 rho (b-1) tag (by omega) (by omega) hrho (by omega) (by omega) ht
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,shortDefectOutcome_weaken (by omega) ho⟩

#print axioms bounded_inner_scan
#print axioms wide_noncritical_return
end H215
