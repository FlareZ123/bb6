
import H215Corridor
namespace H215
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] run

/-- A terminal or pair payload at an A0 cut, retaining the entire unexamined
    right suffix. The lower bound counts only the displayed finite prefix. -/
inductive SuffixOutcome (w : Tape) (mass : Nat) : Config → Prop
  | terminal (k j r tag : Nat) (hk : 3≤k) (hr : r≤1) (ht : tag≤2)
      (hj : tag=2 → j=0) (hm : mass≤2*k+j+terminalSize tag+3*r) :
      SuffixOutcome w mass
        (A0 (pre [true,true] (P k (Ones j (terminalTail tag)))) (cons true (Z r w)))
  | pair (k j r tag : Nat) (hk : 3≤k) (hr : r≤1) (ht : tag≤1)
      (hm : mass≤2*k+j+2+3*tag+3*r) :
      SuffixOutcome w mass
        (A0 (pre [true,true] (P k (Ones j (pairSuffix tag)))) (cons true (Z r w)))
  | extended (k r : Nat) (hk : 3≤k) (hr : r≤1) (hm : mass≤2*k+21+3*r) :
      SuffixOutcome w mass
        (A0 (pre [true,true] (P k (ZZ (Ones 4 (P 6 markTail))))) (cons true (Z r w)))

theorem suffixOutcome_weaken {w : Tape} {a b : Nat} {c : Config}
    (h : a≤b) (hc : SuffixOutcome w b c) : SuffixOutcome w a c := by
  cases hc with
  | terminal k j r tag hk hr ht hj hm => exact .terminal k j r tag hk hr ht hj (by omega)
  | pair k j r tag hk hr ht hm => exact .pair k j r tag hk hr ht (by omega)
  | extended k r hk hr hm => exact .extended k r hk hr (by omega)

theorem c0_suffix_outcome (s a r mass : Nat) (w : Tape) (hr : r≤1)
    (hk : 3≤c0Base s+3*a)
    (hm : mass≤2*(c0Base s+3*a)+3*r+c0Size s) :
    SuffixOutcome w mass
      (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s))) (cons true (Z r w))) := by
  by_cases hs : s=2
  · subst s
    exact .terminal _ 0 r 2 hk hr (by omega) (by omega) (by simp [terminalSize,c0Size] at hm ⊢; omega)
  · have ht : c0Tail s=markTail := by simp [c0Tail,hs,markTail] <;> rfl
    rw [ht]
    exact .terminal _ 0 r 1 hk hr (by omega) (by omega) (by simp [terminalSize,c0Size,hs] at hm ⊢; omega)

theorem pair_suffix_outcome (tag s a r mass : Nat) (w : Tape)
    (htag : tag≤1) (hs : s≤2) (hr : r≤1)
    (hk : 3≤pairOutBase tag s+3*a)
    (hm : mass≤2*(pairOutBase tag s+3*a)+pairOutSize tag s+3*r) :
    SuffixOutcome w mass
      (A0 (pre [true,true] (P (pairOutBase tag s+3*a) (pairOutTail tag s))) (cons true (Z r w))) := by
  by_cases ht : tag=0
  · subst tag
    simp only [pairOutBase,pairOutSize,pairOutTail,ite_true,Nat.zero_add] at hk hm ⊢
    exact .terminal _ 0 r 2 hk hr (by omega) (by omega) (by simpa [terminalSize] using hm)
  · by_cases h2 : s=2
    · simp only [pairOutBase,pairOutSize,pairOutTail,ht,h2,ite_false,ite_true] at hk hm ⊢
      exact .extended _ r hk hr hm
    · have hsize : pairOutSize tag s=3 := by simp [pairOutSize,ht,h2]
      have htail : pairOutTail tag s=markTail := by simp [pairOutTail,ht,h2]
      rw [hsize] at hm
      rw [htail]
      exact .terminal _ 0 r 1 hk hr (by omega) (by omega) (by simpa [terminalSize] using hm)

/-- Pair exit for arbitrary right suffix; no assumption that the trailing
    cells are blank. -/
theorem pair_return_suffix (tag s z a r : Nat) (htag : tag≤1) (hs : s≤2)
    (hz : 3≤z) (ha : z-3+pairEmit tag s=2*a+r) (w : Tape) :
  run (pairCost tag s+14*a) (C0 (Ones s (pairSuffix tag)) (Z z w)) =
  some (A0 (pre [true,true] (P (pairOutBase tag s+3*a) (pairOutTail tag s))) (cons true (Z r w))) := by
  have h₁ := pair_primitive tag s htag hs (Z (z-3) w)
  have hi : Z 3 (Z (z-3) w) = Z z w :=
    (rep_add [true,false,true] 3 (z-3) w).trans (congrArg (fun n => Z n w) (by omega))
  have ho : Z (pairEmit tag s) (Z (z-3) w) = Z (2*a+r) w :=
    (rep_add [true,false,true] (pairEmit tag s) (z-3) w).trans (congrArg (fun n => Z n w) (by omega))
  have halign : Z (2*a+r) w = Z (2*a) (Z r w) := (rep_add [true,false,true] (2*a) r w).symm
  rw [hi,ho,halign,z_align] at h₁
  exact chain h₁ (a_sweep (pairOutBase tag s) a (pairOutTail tag s) (cons true (Z r w)))

theorem terminal_defect_suffix_total (k q p : Nat) (hk : 6≤k) (hp : p≤2) (w : Tape) :
    ∃ t c, 0<t ∧ run t (B1 (P k (ZZ (Ones p blank))) (K (Z q w))) = some c ∧
      SuffixOutcome w (2*k+3*q+p+3) c := by
  let d := k/2
  have hd : 3≤d := by dsimp [d]; omega
  by_cases he : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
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

theorem pair_defect_suffix_total (k q p tag : Nat) (hk : 5≤k) (hp : p≤4) (htag : tag≤1) (w : Tape) :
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

/-- Unary residue one at the end of either a bare or marked payload.
    The extra triple needed by the literal bridge is supplied by K itself. -/
theorem terminal_one_scan_suffix (k q v : Nat) (hk : 2≤k) (w : Tape) :
  run ((6*k+9)*q+2*k+5+(10*(k-2)+147))
    (B1 (P k (J q (cons true blank))) (K (Z v w))) =
    some (B1 (P (k+1) (ZZ (Ones 2 blank))) (K (Z (q+v+2) w))) := by
  have h₁ := one_zero_block k q 0 blank (Z 1 (Z v w))
  have hl : pre [true,false,false] blank=cons true blank := by
    change cons true (cons false (cons false blank))=_
    simp only [terminal_one_blank0]
  rw [hl] at h₁
  unfold pushCorridor at h₁
  simp only [Nat.add_zero] at h₁
  have hz : Z q (Z 1 (Z v w))=Z 1 (Z (q+v) w) := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hz] at h₁
  have h₂ := terminal_one_bridge (k-2) (Z (q+v) w)
  rw [show k-2+3=k+1 by omega] at h₂
  have hz₂ : Z 2 (Z (q+v) w)=Z (q+v+2) w := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hz₂] at h₂
  exact chain h₁ h₂

theorem marked_one_scan_suffix (k q v : Nat) (hk : 2≤k) (w : Tape) :
  run ((6*k+9)*q+2*k+5+(4*(k-2)+42))
    (B1 (P k (J q (Ones 1 markTail))) (K (Z v w))) =
    some (B1 (P (k-2) (ZZ (Ones 4 (P 1 markTail)))) (K (Z (q+v+1) w))) := by
  have h₁ := one_zero_block k q 0 (cons true blank) (Z 1 (Z v w))
  have hl : pre [true,false,false] (cons true blank)=Ones 1 markTail := rfl
  rw [hl] at h₁
  unfold pushCorridor at h₁
  simp only [Nat.add_zero] at h₁
  have hz : Z q (Z 1 (Z v w))=Z 1 (Z (q+v) w) := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hz] at h₁
  have h₂ := marked_one_bridge (k-2) (Z (q+v) w)
  rw [show k-2+3=k+1 by omega] at h₂
  have hz₂ : Z 1 (Z (q+v) w)=Z (q+v+1) w := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hz₂] at h₂
  exact chain h₁ h₂

theorem scan_two_suffix (k v : Nat) (hk : 1≤k) (l w : Tape) :
  run (6*k+9) (B1 (P k (pre [true,true,false] l)) (K (Z v w))) =
    some (B1 (P (k-1) (ZZ l)) (K (Z (v+1) w))) := by
  have h := two_general (k-1) 0 l (Z 1 (Z v w))
  simp only [Nat.add_zero] at h
  rw [show k-1+1=k by omega] at h
  have hz : Z 1 (Z 1 (Z v w)) = Z 1 (Z (v+1) w) := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hz] at h
  exact h

def terminalSuffixScan (k j v tag : Nat) (w : Tape) : Config :=
  B1 (P k (Ones j (terminalTail tag))) (K (Z v w))

/-- All terminal payloads, with an arbitrary untouched right suffix.
    Unlike the closed-blank version, no large nominal-mass hypothesis is
    needed; the returned leading alternating block may be as short as 3. -/
theorem terminal_suffix_scan_total (k j v tag : Nat) (hk : 7≤k)
    (htag : tag≤2) (hj : tag=2 → j=0) (w : Tape) :
  ∃ n c, 0<n ∧ run n (terminalSuffixScan k j v tag w)=some c ∧
    SuffixOutcome w (2*k+j+3*v+terminalSize tag+1) c := by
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
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_total k (q+v) 0 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain he h₂,suffixOutcome_weaken (by omega) ho⟩
    · have he : terminalSuffixScan k j v 0 w=B1 (P k (J q (cons true blank))) (K (Z v w)) := by
        unfold terminalSuffixScan
        rw [hL,h1]
        rfl
      have h₁ := terminal_one_scan_suffix k q v (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_total (k+1) (q+v+2) 2 (by omega) (by omega) w
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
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
      obtain ⟨n,c,hn,h₃,ho⟩ := terminal_defect_suffix_total (k-1) (q+v+1) 0 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,suffixOutcome_weaken (by omega) ho⟩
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
      obtain ⟨n,c,hn,h₂,ho⟩ := terminal_defect_suffix_total k (q+v) 1 (by omega) (by omega) w
      exact ⟨_,c,by omega,chain he h₂,suffixOutcome_weaken (by omega) ho⟩
    · have he : terminalSuffixScan k j v 1 w=B1 (P k (J q (Ones 1 markTail))) (K (Z v w)) := by
        unfold terminalSuffixScan
        rw [hL,h1]
        rfl
      have h₁ := marked_one_scan_suffix k q v (by omega) w
      obtain ⟨n,c,hn,h₂,ho⟩ := pair_defect_suffix_total (k-2) (q+v+1) 4 1 (by omega) (by omega) (by omega) w
      rw [he]
      exact ⟨_,c,by omega,chain h₁ h₂,suffixOutcome_weaken (by omega) ho⟩
    · have he : run ((6*k+9)*q) (terminalSuffixScan k j v 1 w)=
          some (B1 (P k (pre [true,true,false] (pairSuffix 0))) (K (Z (q+v) w))) := by
        unfold terminalSuffixScan
        rw [hL,h2]
        have h := drain_iter k q (pre [true,true,false] (pairSuffix 0)) (Z v w)
        rw [hz] at h
        exact h
      have h₂ := scan_two_suffix k (q+v) (by omega) (pairSuffix 0) w
      obtain ⟨n,c,hn,h₃,ho⟩ := pair_defect_suffix_total (k-1) (q+v+1) 0 0 (by omega) (by omega) (by omega) w
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,suffixOutcome_weaken (by omega) ho⟩
  · have hj0 := hj rfl
    rw [hj0,show terminalSize 2=11 by decide]
    obtain ⟨n,c,hn,h,ho⟩ := pair_defect_suffix_total k v 4 1 (by omega) (by omega) (by omega) w
    exact ⟨n,c,hn,h,suffixOutcome_weaken (by omega) ho⟩

#print axioms terminal_suffix_scan_total
end H215
