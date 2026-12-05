import H215Pure
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The extra residual unary cell on the left changes the terminal-one
    corridor into a marked defect. The entire right suffix is untouched. -/
theorem marked_one_31 (b : Nat) (w : Tape) :
  run 31 (B1 (cons true blank) (cons false (V (b+3) (cons false (Z 1 w))))) =
  some (C1 (cons false (Ones 4 (P 1 markTail))) (V (b+2) (cons false (Z 1 w)))) := rfl

/-- Six literal C0 exits before a final alternating pair, with or without
    the 001 marker. Three input triples suffice uniformly. -/
theorem c0_marker_zero54 (w : Tape) :
  run 54 (C0 (P 1 markTail) (Z 3 w)) =
  some (A0 (pre [true,true] (P 4 markTail)) (cons true (Z 2 w))) := rfl

theorem c0_marker_one50 (w : Tape) :
  run 50 (C0 (Ones 1 (P 1 markTail)) (Z 3 w)) =
  some (A0 (pre [true,true] (P 1 markTail)) (cons true (Z 4 w))) := rfl

theorem c0_marker_two129 (w : Tape) :
  run 129 (C0 (Ones 2 (P 1 markTail)) (Z 3 w)) =
  some (A0 (pre [true,true] (ZZ (Ones 4 (P 6 markTail)))) (cons true (Z 1 w))) := rfl

theorem c0_pair_zero37 (w : Tape) :
  run 37 (C0 (P 1 blank) (Z 3 w)) =
  some (A0 (pre [true,true] (c0Tail 2)) (cons true (Z 1 w))) := rfl

theorem c0_pair_one52 (w : Tape) :
  run 52 (C0 (Ones 1 (P 1 blank)) (Z 3 w)) =
  some (A0 (pre [true,true] (c0Tail 2)) (cons true (Z 2 w))) := rfl

theorem c0_pair_two33 (w : Tape) :
  run 33 (C0 (Ones 2 (P 1 blank)) (Z 3 w)) =
  some (A0 (pre [true,true] (c0Tail 2)) (cons true (Z 1 w))) := rfl

#print axioms marked_one_31
#print axioms c0_marker_zero54
#print axioms c0_marker_one50
#print axioms c0_marker_two129
#print axioms c0_pair_zero37
#print axioms c0_pair_one52
#print axioms c0_pair_two33

attribute [local irreducible] run

theorem marked_one_bridge (b : Nat) (w : Tape) :
  run (4*b+42) (B1 (cons true blank) (cons false (V (b+3) (cons false (Z 1 w))))) =
  some (B1 (P b (ZZ (Ones 4 (P 1 markTail)))) (K (Z 1 w))) := by
  have h₁ := marked_one_31 b w
  have hR : V (b+2) (cons false (Z 1 w)) = cons true (P (b+1) (ZZ (Z 1 w))) := alignV (b+1) (Z 1 w)
  rw [hR] at h₁
  have h₂ := c_sweep (b+1) (cons false (Ones 4 (P 1 markTail))) (ZZ (Z 1 w))
  rw [two_left_align] at h₂
  have h₃ := c_back (P b (ZZ (Ones 4 (P 1 markTail)))) (Z 1 w)
  have h := chain (chain h₁ h₂) h₃
  rw [show 31+4*(b+1)+7=4*b+42 by omega] at h
  exact h

theorem marked_one_scan (k q a : Nat) (hk : 2≤k+a) :
  run ((6*(k+a)+9)*q+2*k+5+(4*(k+a-2)+42))
    (B1 (P k (J q (Ones 1 markTail))) (V a (cons false (Z 1 blank)))) =
  some (B1 (P (k+a-2) (ZZ (Ones 4 (P 1 markTail)))) (K (Z (q+1) blank))) := by
  have h₁ := one_zero_block k q a (cons true blank) (Z 1 blank)
  change run ((6*(k+a)+9)*q+2*k+5) _ =
      some (B1 (cons true blank) (cons false (V (k+a+1) (cons false (Z q (Z 1 blank)))))) at h₁
  have hL : pre [true,false,false] (cons true blank) = Ones 1 markTail := rfl
  rw [hL] at h₁
  have hz : Z q (Z 1 blank) = Z (q+1) blank := rep_add [true,false,true] q 1 blank
  rw [hz] at h₁
  have h₂ := marked_one_bridge (k+a-2) (Z q blank)
  rw [show k+a-2+3=k+a+1 by omega] at h₂
  have hz₂ : Z 1 (Z q blank) = Z (q+1) blank := by
    exact (rep_add [true,false,true] 1 q blank).trans (congrArg (fun n => Z n blank) (by omega))
  rw [hz₂] at h₂
  exact chain h₁ h₂

/-- Here tag 0 denotes the unmarked final pair, and 1 the marked pair. -/
def pairSuffix (tag : Nat) : Tape := P 1 (if tag=0 then blank else markTail)
def pairOutBase (tag s : Nat) : Nat := if tag=0 then 0 else if s=0 then 4 else if s=1 then 1 else 0
def pairOutTail (tag s : Nat) : Tape :=
  if tag=0 then c0Tail 2 else if s=2 then ZZ (Ones 4 (P 6 markTail)) else markTail
def pairOutSize (tag s : Nat) : Nat := if tag=0 then 11 else if s=2 then 21 else 3
def pairEmit (tag s : Nat) : Nat := if tag=0 then (if s=1 then 2 else 1) else
  if s=0 then 2 else if s=1 then 4 else 1
def pairCost (tag s : Nat) : Nat := if tag=0 then (if s=0 then 37 else if s=1 then 52 else 33) else
  if s=0 then 54 else if s=1 then 50 else 129

theorem pair_primitive (tag s : Nat) (htag : tag≤1) (hs : s≤2) (w : Tape) :
  run (pairCost tag s) (C0 (Ones s (pairSuffix tag)) (Z 3 w)) =
  some (A0 (pre [true,true] (P (pairOutBase tag s) (pairOutTail tag s))) (cons true (Z (pairEmit tag s) w))) := by
  have ht : tag=0 ∨ tag=1 := by omega
  have h : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases ht with rfl|rfl <;> rcases h with rfl|rfl|rfl
  · exact c0_pair_zero37 w
  · exact c0_pair_one52 w
  · exact c0_pair_two33 w
  · exact c0_marker_zero54 w
  · exact c0_marker_one50 w
  · exact c0_marker_two129 w

theorem pair_return (tag s z a r : Nat) (htag : tag≤1) (hs : s≤2)
    (hz : 3≤z) (ha : z-3+pairEmit tag s=2*a+r) :
  run (pairCost tag s+14*a) (C0 (Ones s (pairSuffix tag)) (Z z blank)) =
  some (A0 (pre [true,true] (P (pairOutBase tag s+3*a) (pairOutTail tag s))) (cons true (Z r blank))) := by
  have h₁ := pair_primitive tag s htag hs (Z (z-3) blank)
  have hi : Z 3 (Z (z-3) blank) = Z z blank := by
    exact (rep_add [true,false,true] 3 (z-3) blank).trans (congrArg (fun n => Z n blank) (by omega))
  have ho : Z (pairEmit tag s) (Z (z-3) blank) = Z (2*a+r) blank := by
    exact (rep_add [true,false,true] (pairEmit tag s) (z-3) blank).trans (congrArg (fun n => Z n blank) (by omega))
  have halign : Z (2*a+r) blank = Z (2*a) (Z r blank) := (rep_add [true,false,true] (2*a) r blank).symm
  rw [hi,ho,halign,z_align] at h₁
  exact chain h₁ (a_sweep (pairOutBase tag s) a (pairOutTail tag s) (cons true (Z r blank)))

/-- Extended output grammar: the previous terminal families, an arbitrary
    unary block before a single terminal pair, and a longer marked defect.
    No forward-invariance assertion is made for the last two constructors. -/
inductive MarkedOutcome (mass : Nat) : Config → Prop
  | terminal {c} (h : TerminalOutcome mass c) : MarkedOutcome mass c
  | pair (k j r tag : Nat) (hk : 7≤k) (hr : r≤1) (ht : tag≤1)
      (hm : mass≤2*k+j+2+3*tag+3*r) :
      MarkedOutcome mass (A0 (pre [true,true] (P k (Ones j (pairSuffix tag)))) (cons true (Z r blank)))
  | extended (k r : Nat) (hk : 7≤k) (hr : r≤1) (hm : mass≤2*k+21+3*r) :
      MarkedOutcome mass (A0 (pre [true,true] (P k (ZZ (Ones 4 (P 6 markTail))))) (cons true (Z r blank)))

theorem markedOutcome_weaken {a b : Nat} {c : Config} (h : a≤b) (hc : MarkedOutcome b c) : MarkedOutcome a c := by
  cases hc with
  | terminal ht => exact .terminal (terminalOutcome_weaken h ht)
  | pair k j r tag hk hr ht hm => exact .pair k j r tag hk hr ht (by omega)
  | extended k r hk hr hm => exact .extended k r hk hr (by omega)

theorem pair_c0_outcome (tag s a r mass : Nat) (htag : tag≤1) (hs : s≤2) (hr : r≤1)
    (hk : 7≤pairOutBase tag s+3*a)
    (hm : mass≤2*(pairOutBase tag s+3*a)+pairOutSize tag s+3*r) :
    MarkedOutcome mass (A0 (pre [true,true] (P (pairOutBase tag s+3*a) (pairOutTail tag s))) (cons true (Z r blank))) := by
  by_cases ht : tag=0
  · subst tag
    simp only [pairOutBase,pairOutSize,pairOutTail,ite_true,Nat.zero_add] at hk hm ⊢
    exact .terminal ⟨3*a,0,r,2,hk,hr,by omega,by omega,by simp [terminalSize]; omega,rfl⟩
  · by_cases h2 : s=2
    · simp only [pairOutBase,pairOutSize,pairOutTail,ht,h2,ite_false,ite_true] at hk hm ⊢
      exact .extended _ r (by omega) hr (by omega)
    · have hsize : pairOutSize tag s=3 := by simp [pairOutSize,ht,h2]
      have htail : pairOutTail tag s=markTail := by simp [pairOutTail,ht,h2]
      rw [hsize] at hm
      rw [htail]
      exact .terminal ⟨_,0,r,1,hk,hr,by omega,by omega,by simp [terminalSize]; omega,rfl⟩

/-- All parities of a defect before a final pair. The nominal mass excludes
    the fixed outer 11, and includes the explicit terminal word and right triples. -/
theorem pair_defect_total (k q p rho tag : Nat) (hk : 5≤k) (hp : p≤4) (hrho : rho≤1) (htag : tag≤1)
    (hm : 30≤2*k+3*q+p+3*rho+2+3*tag) :
    ∃ t c, 0<t ∧ run t
      (B1 (P k (ZZ (Ones p (pairSuffix tag)))) (V (2*rho) (cons false (Z (q+1) blank))))=some c ∧
      MarkedOutcome (2*k+3*q+p+3*rho+2+3*tag+3) c := by
  let d := k/2
  by_cases he : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    have hd : 3≤d := by omega
    let a := (d+q+rho)/2
    let r := (d+q+rho)%2
    have hsum : d+q+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 7≤3*a+3 := by omega
    have hcases : rho=0 ∨ rho=1 := by omega
    rcases hcases with rfl|rfl
    · have h := even_defect_general d q a r (by omega) hd (Ones p (pairSuffix tag))
      have hl : Ones (d-3) (Ones p (pairSuffix tag)) = Ones (d-3+p) (pairSuffix tag) := rep_add [true] (d-3) p (pairSuffix tag)
      rw [hl] at h
      rw [hkd]
      refine ⟨_,_,by omega,h,.pair _ _ r tag hlarge hr htag ?_⟩
      omega
    · have h := residual_even_from_B d (q+1) a r hd (by omega) (Ones p (pairSuffix tag))
      have hl : Ones (d-2) (Ones p (pairSuffix tag)) = Ones (d-2+p) (pairSuffix tag) := rep_add [true] (d-2) p (pairSuffix tag)
      rw [hl] at h
      rw [hkd]
      refine ⟨_,_,by omega,h,.pair _ _ r tag hlarge hr htag ?_⟩
      omega
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p+rho)/3
    let s := (d+2+p+rho)%3
    let z := e+d+q+2+rho
    let a := (z-3+pairEmit tag s)/2
    let r := (z-3+pairEmit tag s)%2
    have hes : d+2+p+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : z=e+d+q+2+rho := rfl
    have hz3 : 3≤z := by omega
    have ha : z-3+pairEmit tag s=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 7≤pairOutBase tag s+3*a := by
      have ht : tag=0 ∨ tag=1 := by omega
      have hst : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases ht with ht|ht <;> rcases hst with hst|hst|hst <;>
        simp [pairOutBase,pairEmit,ht,hst] at ha ⊢ <;> omega
    have hgrowth : 2*k+3*q+p+3*rho+2+3*tag+3≤2*(pairOutBase tag s+3*a)+pairOutSize tag s+3*r := by
      have ht : tag=0 ∨ tag=1 := by omega
      have hst : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases ht with ht|ht <;> rcases hst with hst|hst|hst <;>
        simp [pairOutBase,pairOutSize,pairEmit,ht,hst] at ha ⊢ <;> omega
    have hout := pair_c0_outcome tag s a r _ htag hs hr hlarge hgrowth
    have h₂ := pair_return tag s z a r htag hs hz3 ha
    have hpos : 0<pairCost tag s := by
      have ht : tag=0 ∨ tag=1 := by omega
      have hst : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases ht with ht|ht <;> rcases hst with hst|hst|hst <;> simp [pairCost,ht,hst]
    have hcases : rho=0 ∨ rho=1 := by omega
    rcases hcases with rfl|rfl
    · have h₁ := odd_defect_unary_tail_w d q p e s (by omega) (pairSuffix tag) blank
      rw [show e+d+q+2=z by omega] at h₁
      rw [hkd]
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      simpa only [hkd] using hout
    · have h₁ := residual_odd_phase d q p e s (by omega) (pairSuffix tag)
      rw [show e+d+q+3=z by omega] at h₁
      rw [hkd]
      refine ⟨_,_,by omega,chain h₁ h₂,?_⟩
      simpa only [hkd] using hout

#print axioms marked_one_bridge
#print axioms marked_one_scan
#print axioms pair_return
#print axioms pair_defect_total

theorem marked_terminal_total (k j rho : Nat) (hk : 7≤k) (hrho : rho≤1)
    (hm : 32≤2*k+j+3*rho+3) :
    ∃ t c, 0<t ∧ run t (terminalSection k j rho 1)=some c ∧
      MarkedOutcome (2*k+j+3*rho+4) c := by
  let q := j/3
  let s := j%3
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j markTail = J q (Ones s markTail) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n markTail) hjs).trans (rep_add [true] (3*q) s markTail).symm
  have hc : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hc with h0|h1|h2
  · have h₁ := terminal_drain_uniform k q rho hrho (ZZ (Ones 1 blank))
    have h₁' : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (terminalSection k j rho 1)=
        some (B1 (P k (ZZ (Ones 1 blank))) (V (2*rho) (cons false (Z (q+1) blank)))) := by
      change run _ (A0 (pre [true,true] (P k (Ones j markTail))) (cons true (Z rho blank))) = _
      rw [hL,h0]
      exact h₁
    obtain ⟨t,c,ht,h₂,hout⟩ := terminal_defect_total k q 1 rho (by omega) (by omega) hrho (by omega)
    exact ⟨_,c,by omega,chain h₁' h₂,.terminal (terminalOutcome_weaken (by omega) hout)⟩
  · have h₁ := terminal_entry_uniform rho hrho (P k (J q (Ones 1 markTail)))
    have h₁' : run (terminalEntryCost rho) (terminalSection k j rho 1)=
        some (B1 (P k (J q (Ones 1 markTail))) (V (2*rho) (cons false (Z 1 blank)))) := by
      change run _ (A0 (pre [true,true] (P k (Ones j markTail))) (cons true (Z rho blank))) = _
      rw [hL,h1]
      exact h₁
    have h₂ := marked_one_scan k q (2*rho) (by omega)
    obtain ⟨t,c,ht,h₃,hout⟩ := pair_defect_total (k+2*rho-2) (q+1) 4 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have he : K (Z (q+1) blank) = V (2*0) (cons false (Z ((q+1)+1) blank)) := by rfl
    rw [he] at h₂
    exact ⟨_,c,by omega,chain (chain h₁' h₂) h₃,markedOutcome_weaken (by omega) hout⟩
  · have h₁ := terminal_drain_uniform k q rho hrho (pre [true,true,false] (pairSuffix 0))
    have h₁' : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (terminalSection k j rho 1)=
        some (B1 (P k (pre [true,true,false] (pairSuffix 0))) (V (2*rho) (cons false (Z (q+1) blank)))) := by
      change run _ (A0 (pre [true,true] (P k (Ones j markTail))) (cons true (Z rho blank))) = _
      rw [hL,h2]
      exact h₁
    have h₂ := two_general (k-1) (2*rho) (pairSuffix 0) (Z (q+1) blank)
    rw [show k-1+1=k by omega] at h₂
    have hz : Z 1 (Z (q+1) blank)=Z ((q+1)+1) blank := by
      exact (rep_add [true,false,true] 1 (q+1) blank).trans (congrArg (fun n => Z n blank) (by omega))
    rw [hz] at h₂
    obtain ⟨t,c,ht,h₃,hout⟩ := pair_defect_total (k-1) (q+1) 0 rho 0 (by omega) (by omega) hrho (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain h₁' h₂) h₃,markedOutcome_weaken (by omega) hout⟩

theorem special_terminal_total (k rho : Nat) (hk : 7≤k) (hrho : rho≤1)
    (hm : 32≤2*k+3*rho+11) :
    ∃ t c, 0<t ∧ run t (terminalSection k 0 rho 2)=some c ∧ MarkedOutcome (2*k+3*rho+12) c := by
  have h₁ := terminal_entry_uniform rho hrho (P k (ZZ (Ones 4 (pairSuffix 1))))
  obtain ⟨t,c,ht,h₂,hout⟩ := pair_defect_total k 0 4 rho 1 (by omega) (by omega) hrho (by omega) (by omega)
  exact ⟨_,c,by omega,chain h₁ h₂,markedOutcome_weaken (by omega) hout⟩

theorem terminal_all_total (mass : Nat) {c : Config} (hm : 32≤mass) (hc : TerminalOutcome mass c) :
    ∃ t e, 0<t ∧ run t c=some e ∧ MarkedOutcome (mass+1) e := by
  obtain ⟨k,j,r,tag,hk,hr,htag,hj,hM,rfl⟩ := hc
  have ht : tag=0 ∨ tag=1 ∨ tag=2 := by omega
  rcases ht with rfl|rfl|rfl
  · simp [terminalSize] at hM
    obtain ⟨t,e,ht,h,ho⟩ := bare_terminal_total k j r hk hr (by omega)
    exact ⟨t,e,ht,h,.terminal (terminalOutcome_weaken (by omega) ho)⟩
  · simp [terminalSize] at hM
    obtain ⟨t,e,ht,h,ho⟩ := marked_terminal_total k j r hk hr (by omega)
    exact ⟨t,e,ht,h,markedOutcome_weaken (by omega) ho⟩
  · have hj0 := hj rfl
    subst j
    simp [terminalSize] at hM
    obtain ⟨t,e,ht,h,ho⟩ := special_terminal_total k r hk hr (by omega)
    exact ⟨t,e,ht,h,markedOutcome_weaken (by omega) ho⟩

#print axioms marked_terminal_total
#print axioms special_terminal_total
#print axioms terminal_all_total

theorem lift_terminal_all_total {c : BB6Coverage.Config} (mass : Nat) (hm : 32≤mass) (hc : TerminalOutcome mass (relative c)) :
    ∃ t e, 0<t ∧ BB6Coverage.run table t c=some e ∧ MarkedOutcome (mass+1) (relative e) := by
  obtain ⟨t,d,ht,h,hd⟩ := terminal_all_total mass hm hc
  obtain ⟨e,he,her⟩ := lift_run h
  refine ⟨t,e,ht,he,?_⟩
  rw [her]
  exact hd

#print axioms lift_terminal_all_total
end H215
