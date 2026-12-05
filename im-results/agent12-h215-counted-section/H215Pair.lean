import H215Marked
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The remaining marked C0 exits, preserving any right suffix. -/
theorem c0_terminal_mark_zero54 (w : Tape) :
  run 54 (C0 markTail (Z 3 w)) =
  some (A0 (pre [true,true] (c0Tail 2)) (cons true (Z 2 w))) := rfl

theorem c0_terminal_mark_one118 (w : Tape) :
  run 118 (C0 (Ones 1 markTail) (Z 3 w)) =
  some (A0 (pre [true,true] (P 6 markTail)) (cons true (Z 2 w))) := rfl

theorem c0_terminal_mark_two52 (w : Tape) :
  run 52 (C0 (Ones 2 markTail) (Z 3 w)) =
  some (A0 (pre [true,true] (P 4 markTail)) (cons true (Z 2 w))) := rfl

#print axioms c0_terminal_mark_zero54
#print axioms c0_terminal_mark_one118
#print axioms c0_terminal_mark_two52

attribute [local irreducible] run

def markedExitBase (s : Nat) : Nat := if s=0 then 0 else if s=1 then 6 else 4
def markedExitTag (s : Nat) : Nat := if s=0 then 2 else 1
def markedExitCost (s : Nat) : Nat := if s=0 then 54 else if s=1 then 118 else 52

theorem c0_terminal_mark (s : Nat) (hs : s≤2) (w : Tape) :
  run (markedExitCost s) (C0 (Ones s markTail) (Z 3 w)) =
  some (A0 (pre [true,true] (P (markedExitBase s) (terminalTail (markedExitTag s)))) (cons true (Z 2 w))) := by
  have h : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact c0_terminal_mark_zero54 w
  · exact c0_terminal_mark_one118 w
  · exact c0_terminal_mark_two52 w

theorem c0_terminal_mark_return (s z a r : Nat) (hs : s≤2) (hz : 3≤z)
    (ha : z-1=2*a+r) :
  run (markedExitCost s+14*a) (C0 (Ones s markTail) (Z z blank)) =
  some (terminalSection (markedExitBase s+3*a) 0 r (markedExitTag s)) := by
  have h₁ := c0_terminal_mark s hs (Z (z-3) blank)
  have hi : Z 3 (Z (z-3) blank) = Z z blank := by
    exact (rep_add [true,false,true] 3 (z-3) blank).trans (congrArg (fun n => Z n blank) (by omega))
  have ho : Z 2 (Z (z-3) blank) = Z (2*a+r) blank := by
    exact (rep_add [true,false,true] 2 (z-3) blank).trans (congrArg (fun n => Z n blank) (by omega))
  have halign : Z (2*a+r) blank = Z (2*a) (Z r blank) := (rep_add [true,false,true] (2*a) r blank).symm
  rw [hi,ho,halign,z_align] at h₁
  exact chain h₁ (a_sweep (markedExitBase s) a (terminalTail (markedExitTag s)) (cons true (Z r blank)))

/-- Uniform defect reduction with arbitrary left suffix. The full clock
    is kept, and the formula handles both permitted right residues. -/
def evenDefectClock (d rho a : Nat) : Nat := if rho=0 then d*(6*d+15)+21+14*a else d*(6*d+27)+38+14*a

theorem even_defect_uniform (d q p rho a r : Nat) (hd : 3≤d) (hrho : rho≤1)
    (ha : d+q+rho=2*a+r) (l : Tape) :
  run (evenDefectClock d rho a)
    (B1 (P (2*d) (ZZ (Ones p l))) (V (2*rho) (cons false (Z (q+1) blank)))) =
  some (A0 (pre [true,true] (P (3*a+3) (Ones (d-3+rho+p) l))) (cons true (Z r blank))) := by
  have hcases : rho=0 ∨ rho=1 := by omega
  rcases hcases with rfl|rfl
  · have h := even_defect_general d q a r (by omega) hd (Ones p l)
    have hl : Ones (d-3) (Ones p l) = Ones (d-3+p) l := rep_add [true] (d-3) p l
    rw [hl] at h
    change run (d*(6*d+15)+21+14*a) (B1 (P (2*d) (ZZ (Ones p l))) (K (Z q blank))) = _
    exact h
  · have h := residual_even_from_B d (q+1) a r hd (by omega) (Ones p l)
    have hl : Ones (d-2) (Ones p l) = Ones (d-3+1+p) l := (rep_add [true] (d-2) p l).trans (congrArg (fun n => Ones n l) (by omega))
    rw [hl] at h
    simpa [evenDefectClock] using h

def oddDefectClock (d rho e : Nat) : Nat := if rho=0 then d*(6*d+21)+16+9*e else d*(6*d+33)+39+9*e

theorem odd_defect_uniform (d q p rho e s : Nat) (hrho : rho≤1)
    (he : d+2+p+rho=3*e+s) (l : Tape) :
  run (oddDefectClock d rho e)
    (B1 (P (2*d+1) (ZZ (Ones p l))) (V (2*rho) (cons false (Z (q+1) blank)))) =
  some (C0 (Ones s l) (Z (e+d+q+2+rho) blank)) := by
  have hcases : rho=0 ∨ rho=1 := by omega
  rcases hcases with rfl|rfl
  · have h := odd_defect_unary_tail_w d q p e s (by omega) l blank
    change run (d*(6*d+21)+16+9*e) (B1 (P (2*d+1) (ZZ (Ones p l))) (K (Z q blank))) = _
    exact h
  · have h := residual_odd_phase d q p e s (by omega) l
    simpa [oddDefectClock] using h

/-- A defect before a unary prefix and final marker returns to one of the
    original terminal families. No bounded search over k or q is used. -/
theorem marked_defect_total (k q p rho : Nat) (hk : 6≤k) (hp : p≤4) (hrho : rho≤1)
    (hm : 30≤2*k+3*q+p+3*rho+3) :
  ∃ t c, 0<t ∧ run t
    (B1 (P k (ZZ (Ones p markTail))) (V (2*rho) (cons false (Z (q+1) blank)))) = some c ∧
    TerminalOutcome (2*k+3*q+p+3*rho+6) c := by
  let d := k/2
  have hd : 3≤d := by dsimp [d]; omega
  by_cases hp : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    let a := (d+q+rho)/2
    let r := (d+q+rho)%2
    have ha : d+q+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 7≤3*a+3 := by omega
    have h := even_defect_uniform d q p rho a r hd hrho ha markTail
    have hpos : 0<evenDefectClock d rho a := by unfold evenDefectClock; split <;> omega
    rw [← hkd] at h
    refine ⟨_,_,hpos,h,3*a+3,d-3+rho+p,r,1,hlarge,hr,by omega,by omega,?_,rfl⟩
    simp [terminalSize]
    omega
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+2+p+rho)/3
    let s := (d+2+p+rho)%3
    let z := e+d+q+2+rho
    let a := (z-1)/2
    let r := (z-1)%2
    have he : d+2+p+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : z=e+d+q+2+rho := rfl
    have ha : z-1=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hlarge : 7≤markedExitBase s+3*a := by
      have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hcases with h0|h1|h2
      · simp [markedExitBase,h0]; omega
      · simp [markedExitBase,h1]; omega
      · simp [markedExitBase,h2]; omega
    have hmass : 2*k+3*q+p+3*rho+6≤2*(markedExitBase s+3*a)+3*r+terminalSize (markedExitTag s) := by
      have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hcases with h0|h1|h2
      · simp [markedExitBase,markedExitTag,terminalSize,h0]; omega
      · simp [markedExitBase,markedExitTag,terminalSize,h1]; omega
      · simp [markedExitBase,markedExitTag,terminalSize,h2]; omega
    have htag : markedExitTag s≤2 := by unfold markedExitTag; split <;> omega
    have h₁ := odd_defect_uniform d q p rho e s hrho he markTail
    have h₂ := c0_terminal_mark_return s z a r hs (by omega) ha
    rw [← hkd,← hz] at h₁
    have hpos : 0<oddDefectClock d rho e := by unfold oddDefectClock; split <;> omega
    exact ⟨_,_,by omega,chain h₁ h₂,_,0,r,_,hlarge,hr,htag,by omega,by omega,rfl⟩

#print axioms even_defect_uniform
#print axioms odd_defect_uniform
#print axioms c0_terminal_mark_return
#print axioms marked_defect_total

def pairSection (k j rho tag : Nat) : Config :=
  A0 (pre [true,true] (P k (Ones j (pairSuffix tag)))) (cons true (Z rho blank))

theorem pair_noncritical_total (k j rho tag : Nat) (hk : 7≤k) (hrho : rho≤1) (htag : tag≤1)
    (hm : 32≤2*k+j+2+3*tag+3*rho) (hn : tag=1 → j%3≠1) :
  ∃ t c, 0<t ∧ run t (pairSection k j rho tag)=some c ∧
    TerminalOutcome (2*k+j+2+3*tag+3*rho+1) c := by
  let q := j/3
  let s := j%3
  let l := if tag=0 then blank else markTail
  have hjs : j=3*q+s := by dsimp [q,s]; omega
  have hs : s≤2 := by dsimp [s]; omega
  have hL : Ones j (pairSuffix tag) = J q (Ones s (pairSuffix tag)) := by
    rw [j_ones]
    exact (congrArg (fun n => Ones n (pairSuffix tag)) hjs).trans (rep_add [true] (3*q) s (pairSuffix tag)).symm
  have htail : pairSuffix tag=P 1 l := rfl
  have hblank : ZZ blank=blank := by change cons false (cons false blank)=blank; simp only [terminal_one_blank0]
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with h0|h1|h2
  · have h₁ := terminal_drain_uniform k q rho hrho (pairSuffix tag)
    have he : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (pairSection k j rho tag)=
        some (B1 (P (k+1) l) (V (2*rho) (cons false (Z (q+1) blank)))) := by
      unfold pairSection
      rw [hL,h0]
      change run _ (A0 (pre [true,true] (P k (J q (pairSuffix tag)))) (cons true (Z rho blank))) = _
      rw [htail,Padd] at h₁
      rw [htail] at *
      exact h₁
    by_cases ht : tag=0
    · have hbl : l=ZZ (Ones 0 blank) := by dsimp [l]; rw [if_pos ht]; exact hblank.symm
      rw [hbl] at he
      obtain ⟨t,c,htm,h₂,ho⟩ := terminal_defect_total (k+1) q 0 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain he h₂,terminalOutcome_weaken (by omega) ho⟩
    · have hmk : l=ZZ (Ones 1 blank) := by dsimp [l]; rw [if_neg ht]; rfl
      rw [hmk] at he
      obtain ⟨t,c,htm,h₂,ho⟩ := terminal_defect_total (k+1) q 1 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain he h₂,terminalOutcome_weaken (by omega) ho⟩
  · have ht : tag=0 := by
      by_cases ht0 : tag=0
      · exact ht0
      · have ht1 : tag=1 := by omega
        exact False.elim (hn ht1 h1)
    have hl : pairSuffix tag=P 1 blank := by simp [pairSuffix,ht]
    have he : run (terminalEntryCost rho) (pairSection k j rho tag)=
        some (B1 (P k (J q (pre [true,false,true] blank))) (V (2*rho) (cons false (Z 1 blank)))) := by
      unfold pairSection
      rw [hL,h1,hl]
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
    obtain ⟨t,c,htm,h₄,ho⟩ := terminal_defect_total (k+2*rho+1) (q+2) 2 0 (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain (chain he h₂) h₃) h₄,terminalOutcome_weaken (by omega) ho⟩
  · have he : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (pairSection k j rho tag)=
        some (B1 (P k (pre [true,true,false] (Ones 1 l))) (V (2*rho) (cons false (Z (q+1) blank)))) := by
      unfold pairSection
      rw [hL,h2,htail]
      exact terminal_drain_uniform k q rho hrho (pre [true,true,false] (Ones 1 l))
    have h₂ := two_general (k-1) (2*rho) (Ones 1 l) (Z (q+1) blank)
    rw [show k-1+1=k by omega] at h₂
    have hz : Z 1 (Z (q+1) blank)=Z ((q+1)+1) blank := by
      exact (rep_add [true,false,true] 1 (q+1) blank).trans (congrArg (fun n => Z n blank) (by omega))
    rw [hz] at h₂
    by_cases ht : tag=0
    · have hl : l=blank := by simp [l,ht]
      rw [hl] at he h₂
      obtain ⟨t,c,htm,h₃,ho⟩ := terminal_defect_total (k-1) (q+1) 1 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,terminalOutcome_weaken (by omega) ho⟩
    · have hl : l=markTail := by simp [l,ht]
      rw [hl] at he h₂
      obtain ⟨t,c,htm,h₃,ho⟩ := marked_defect_total (k-1) (q+1) 1 rho (by omega) (by omega) hrho (by omega)
      exact ⟨_,c,by omega,chain (chain he h₂) h₃,terminalOutcome_weaken (by omega) ho⟩

#print axioms pair_noncritical_total

theorem lift_pair_noncritical_total {c : BB6Coverage.Config} (k j rho tag : Nat) (hk : 7≤k) (hrho : rho≤1) (htag : tag≤1)
    (hm : 32≤2*k+j+2+3*tag+3*rho) (hn : tag=1 → j%3≠1)
    (hc : relative c = pairSection k j rho tag) :
  ∃ t e, 0<t ∧ BB6Coverage.run table t c=some e ∧
    TerminalOutcome (2*k+j+2+3*tag+3*rho+1) (relative e) := by
  obtain ⟨t,d,ht,h,hd⟩ := pair_noncritical_total k j rho tag hk hrho htag hm hn
  have h' : run t (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  refine ⟨t,e,ht,he,?_⟩
  rw [her]
  exact hd

#print axioms lift_pair_noncritical_total
end H215
