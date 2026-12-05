import H215Pair
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Boundary cases of a nested corridor, with arbitrary untouched left tail. -/
theorem last_marker_zero26 (l : Tape) :
  run 26 (A0 (pre [true,true] l) (cons true (Z 1 (K blank)))) =
  some (B1 (P 4 l) (K blank)) := rfl

theorem zero_nested_zero26 (l : Tape) :
  run 26 (A0 (pre [true,true] (P 1 l)) (K blank)) =
  some (B1 l (pre [false,true,false,false] (Z 2 blank))) := rfl

theorem exit_single8 (l : Tape) :
  run 8 (A0 (pre [true,true] l) (K (Z 1 blank))) =
  some (A0 (pre [true,true] (ZZ (Ones 4 l))) (cons true blank)) := rfl

#print axioms last_marker_zero26
#print axioms zero_nested_zero26
#print axioms exit_single8

attribute [local irreducible] run

def generalCriticalClock (k q rho t : Nat) : Nat :=
  terminalEntryCost rho+(6*(k+2*rho)+9)*q+2*k+278+innerTotal t

/-- Independent k,q and residual-right flag. The old F identity is a
    special case, not an arithmetic constraint on this cubic shuttle. -/
theorem critical_pair_nested (k q rho t r : Nat) (hrho : rho≤1)
    (hkr : k+2*rho=2+(r+2*t)) :
  run (generalCriticalClock k q rho t) (pairSection k (3*q+1) rho 1) =
  some (inner t r (K (Z q blank))) := by
  let l := pre [true,false,true,false,false,true] blank
  let w := K (Z q blank)
  have hL : Ones (3*q+1) (pairSuffix 1) = J q l := by
    rw [j_ones]
    exact (rep_add [true] (3*q) 1 (pairSuffix 1)).symm
  have h₁ := terminal_drain_uniform k q rho hrho l
  have h₁' : run (terminalEntryCost rho+(6*(k+2*rho)+9)*q) (pairSection k (3*q+1) rho 1)=
      some (B1 (P k l) (V (2*rho) (cons false (Z (q+1) blank)))) := by
    unfold pairSection
    rw [hL]
    exact h₁
  have h₂ := b_sweep k l (V (2*rho) w)
  rw [Vadd,hkr,← Vadd] at h₂
  have h₃ := critical_seed278 (V (r+2*t) w)
  have h₄ := inner_iter t r w
  exact chain (chain (chain h₁' h₂) h₃) h₄

/-- If one alternating pair remains in the nested corridor, the entire
    return is terminal; q may be arbitrary, including zero. -/
theorem critical_pair_odd_total (k q rho t : Nat) (hrho : rho≤1)
    (hkr : k+2*rho=2+(1+2*t)) (hk : 7≤k) :
  ∃ n c, 0<n ∧ run n (pairSection k (3*q+1) rho 1)=some c ∧
    TerminalOutcome (2*k+3*q+6+3*rho+1) c := by
  let l := P (6*t+12) (J (t+1) (cons true blank))
  have h₁ := critical_pair_nested k q rho t 1 hrho hkr
  have h₂ := inner_last t (K (Z q blank))
  by_cases hq : q=0
  · subst q
    have h₃ := last_marker_zero26 l
    dsimp [l] at h₃
    rw [Padd,show 4+(6*t+12)=6*t+16 by omega] at h₃
    have h₄ := terminal_one_scan (6*t+16) (t+1) 0 0 (by omega)
    simp only [Nat.add_zero] at h₄
    obtain ⟨n,c,hn,h₅,ho⟩ := terminal_defect_total (6*t+17) (t+3) 2 0 (by omega) (by omega) (by omega) (by omega)
    rw [show 6*t+16+1=6*t+17 by omega,show t+1+2=t+3 by omega] at h₄
    exact ⟨_,c,by omega,chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅,terminalOutcome_weaken (by omega) ho⟩
  · let a := (q-1)/2
    let r := (q-1)%2
    have ha : q=1+2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h₃ := last_marker22 l (Z (2*a) (Z r blank))
    have hz : Z 1 (Z (2*a) (Z r blank))=Z q blank := by
      have h : Z (2*a) (Z r blank)=Z (2*a+r) blank := rep_add [true,false,true] (2*a) r blank
      rw [h]
      exact (rep_add [true,false,true] 1 (2*a+r) blank).trans (congrArg (fun n => Z n blank) (by omega))
    dsimp [l] at h₃
    rw [hz,Padd,z_align] at h₃
    have h₄ := a_sweep (5+(6*t+12)) a (J (t+1) (cons true blank)) (cons true (Z r blank))
    have h := chain (chain (chain h₁ h₂) h₃) h₄
    have hl : J (t+1) (cons true blank)=Ones (3*t+4) blank := by
      rw [j_ones]
      exact (rep_add [true] (3*(t+1)) 1 blank).trans (congrArg (fun n => Ones n blank) (by omega))
    rw [hl] at h
    refine ⟨_,_,by omega,h,5+(6*t+12)+3*a,3*t+4,r,0,by omega,hr,by omega,by omega,?_,rfl⟩
    simp [terminalSize]
    omega

/-- The even positive triple count is converted into one new defect, before
    splitting by the parity of the newly generated alternating block. -/
theorem nested_even_triples_core (a : Nat) (l : Tape) :
  run (32*a+47) (A0 (pre [true,true] l) (K (Z (2*a+2) blank))) =
  some (B1 (P (3*a) (ZZ (Ones 5 l))) (K (Z 1 blank))) := by
  let k := 3*a
  have h₁ := exit_seed8 l (Z (2*a) blank)
  have hz : Z 2 (Z (2*a) blank)=Z (2*a+2) blank :=
    (rep_add [true,false,true] 2 (2*a) blank).trans (congrArg (fun n => Z n blank) (by omega))
  rw [hz,exit_align] at h₁
  have h₂ := a_sweep 0 a (ZZ (Ones 4 l)) (pre [true,true,false,true] blank)
  simp only [Nat.zero_add] at h₂
  have h₃ := exit_one (P k (ZZ (Ones 4 l)))
  have hb : V 2 blank=V 2 (cons false blank) := by rw [terminal_one_blank0]
  rw [hb] at h₃
  have h₄ := b_drain_general 0 2 (P k (ZZ (Ones 4 l))) blank
  have h₅ := b_sweep k (ZZ (Ones 4 l)) (V 2 (cons false (Z 1 blank)))
  rw [Vadd] at h₅
  have h₆ := exit_six (Ones 3 l) (V (k+1) (cons false (Z 1 blank)))
  rw [Vadd,show 1+(k+1)=k+2 by omega] at h₆
  have hL : pre [false,false,true] (Ones 3 l)=ZZ (Ones 4 l) := rfl
  rw [hL] at h₆
  have hR : C1 (cons false (pre [true,true] (Ones 3 l))) (V (k+2) (cons false (Z 1 blank)))=
    C1 (cons false (Ones 5 l)) (cons true (P (k+1) (ZZ (Z 1 blank)))) := by rw [alignV]; rfl
  rw [hR] at h₆
  have h₇ := c_sweep (k+1) (cons false (Ones 5 l)) (ZZ (Z 1 blank))
  have hs (v : Tape) : pre [true] v=cons true v := rfl
  rw [hs,two_left_align] at h₇
  have h₈ := c_back (P k (ZZ (Ones 5 l))) (Z 1 blank)
  have h := chain (chain (chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈
  rw [show 8+14*a+1+(6*(0+2)+9)+2*k+6+4*(k+1)+7=32*a+47 by dsimp [k]; omega] at h
  exact h

/-- Every positive odd triple count creates the other defect, including the
    small count one. The complete left suffix remains arbitrary. -/
theorem nested_odd_triples_core (a : Nat) (l : Tape) :
  run (18+14*a) (A0 (pre [true,true] l) (K (Z (2*a+1) blank))) =
  some (B1 (P (3*a) (ZZ (Ones 4 l))) (K blank)) := by
  cases a with
  | zero =>
    have h := chain (exit_single8 l) (terminal_entry_uniform 0 (by omega) (ZZ (Ones 4 l)))
    exact h
  | succ a =>
    have h₁ := exit_seed8 l (Z (2*a+1) blank)
    have hz : Z 2 (Z (2*a+1) blank)=Z (2*(a+1)+1) blank :=
      (rep_add [true,false,true] 2 (2*a+1) blank).trans (congrArg (fun n => Z n blank) (by omega))
    have hz₁ : Z (2*a+1) blank=Z (2*a) (Z 1 blank) := (rep_add [true,false,true] (2*a) 1 blank).symm
    rw [hz,hz₁,exit_align] at h₁
    have hR : pre [true,true,false,true] (Z 1 blank)=S 1 (cons true blank) := rfl
    rw [hR] at h₁
    have h₂ := a_sweep 0 a (ZZ (Ones 4 l)) (S 1 (cons true blank))
    simp only [Nat.zero_add] at h₂
    have h₃ := a_sweep (3*a) 1 (ZZ (Ones 4 l)) (cons true blank)
    have h₄ := terminal_entry_uniform 0 (by omega) (P (3*a+3) (ZZ (Ones 4 l)))
    have h := chain (chain (chain h₁ h₂) h₃) h₄
    rw [show 8+14*a+14*1+terminalEntryCost 0=18+14*(a+1) by simp [terminalEntryCost]; omega,
      show 3*a+3=3*(a+1) by omega] at h
    exact h

#print axioms critical_pair_nested
#print axioms critical_pair_odd_total
#print axioms nested_even_triples_core
#print axioms nested_odd_triples_core

def nestedPayload (t : Nat) : Tape := P (6*t+9) (J t (cons true blank))
def frameTail (tag z : Nat) : Tape := if tag=0 then Z z blank else pre [true,false,false] (Z z blank)
def innerFrame (b t z tag : Nat) : Config := B1 (P b (J t (cons true blank))) (cons false (frameTail tag z))

/-- The two types of cut after the full cubic phase with no residual pair.
    A double block retains its exact inner payload. A frame cut has moved
    the old outer block to the right, with a possible 100 boundary. -/
inductive NestedEvenOutput (t : Nat) : Config → Prop
  | double (k j r : Nat) (hk : 3≤k) (hr : r≤1) :
      NestedEvenOutput t (A0 (pre [true,true] (P k (Ones j (nestedPayload t)))) (cons true (Z r blank)))
  | frame (b z tag : Nat) (hb : 6*t+7≤b ∧ b≤6*t+9) (hz : 2≤z) (ht : tag≤1) :
      NestedEvenOutput t (innerFrame b t z tag)

/-- Reduce every defect created at a positive-triple zero-pair nested exit.
    The small outer block a=0 is handled directly, not by an invalid d>=3 argument. -/
theorem nested_defect_reduce (a eps t : Nat) (heps : eps≤1) :
  ∃ n c, 0<n ∧ run n
    (B1 (P (3*a) (ZZ (Ones (4+eps) (nestedPayload t)))) (K (Z eps blank)))=some c ∧
    NestedEvenOutput t c := by
  let l := nestedPayload t
  by_cases ha0 : a=0
  · subst a
    have h := even_finish (Ones (1+eps) l) (Z eps blank)
    have hl : J 1 (Ones (1+eps) l)=Ones (4+eps) l := by
      rw [j_ones]
      exact (rep_add [true] (3*1) (1+eps) l).trans (congrArg (fun n => Ones n l) (by omega))
    rw [hl] at h
    exact ⟨21,_,by omega,h,.double 3 (1+eps) eps (by omega) heps⟩
  · let d := (3*a)/2
    by_cases hpar : a%2=0
    · have hkd : 3*a=2*d := by dsimp [d]; omega
      have hd : 3≤d := by omega
      let u := (d+eps)/2
      let r := (d+eps)%2
      have hu : d+eps=2*u+r := by dsimp [u,r]; omega
      have hr : r≤1 := by dsimp [r]; omega
      have h := even_defect_uniform d eps (4+eps) 0 u r hd (by omega) (by omega) l
      change run (evenDefectClock d 0 u) (B1 (P (2*d) (ZZ (Ones (4+eps) l))) (K (Z eps blank))) = _ at h
      rw [← hkd] at h
      have hpos : 0<evenDefectClock d 0 u := by simp [evenDefectClock]; omega
      exact ⟨_,_,hpos,h,.double _ _ r (by omega) hr⟩
    · have hkd : 3*a=2*d+1 := by dsimp [d]; omega
      let e := (d+6+eps)/3
      let s := (d+6+eps)%3
      let z := e+d+eps+2
      have hes : d+6+eps=3*e+s := by dsimp [e,s]; omega
      have hs : s≤2 := by dsimp [s]; omega
      have hz : z=e+d+eps+2 := rfl
      have h₁ := odd_defect_uniform d eps (4+eps) 0 e s (by omega) (by omega) l
      change run (oddDefectClock d 0 e) (B1 (P (2*d+1) (ZZ (Ones (4+eps) l))) (K (Z eps blank))) =
        some (C0 (Ones s l) (Z (e+d+eps+2) blank)) at h₁
      rw [← hkd,← hz] at h₁
      have hpos : 0<oddDefectClock d 0 e := by simp [oddDefectClock]; omega
      have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hcases with h0|h1|h2
      · rw [h0] at h₁
        have h₂ := c0_nonterminal_zero (6*t+7) (J t (cons true blank)) (Z z blank)
        rw [show 6*t+7+2=6*t+9 by omega] at h₂
        exact ⟨_,_,by omega,chain h₁ h₂,.frame (6*t+7) z 1 (by omega) (by omega) (by omega)⟩
      · rw [h1] at h₁
        have h₂ := c0_nonterminal_one (6*t+9) (J t (cons true blank)) (Z z blank)
        exact ⟨_,_,by omega,chain h₁ h₂,.frame (6*t+9) z 0 (by omega) (by omega) (by omega)⟩
      · rw [h2] at h₁
        have h₂ := c0_nonterminal_two (6*t+8) (J t (cons true blank)) (Z z blank)
        rw [show 6*t+8+1=6*t+9 by omega] at h₂
        exact ⟨_,_,by omega,chain h₁ h₂,.frame (6*t+8) z 1 (by omega) (by omega) (by omega)⟩

/-- The cubic critical phase is now completely reduced for both k parities
    and every q; this theorem gives the zero-residual-pair cut. -/
theorem critical_pair_even_reduce (k q rho t : Nat) (hrho : rho≤1)
    (hkr : k+2*rho=2+2*t) :
  ∃ n c, 0<n ∧ run n (pairSection k (3*q+1) rho 1)=some c ∧ NestedEvenOutput t c := by
  have h₁ := critical_pair_nested k q rho t 0 hrho (by omega)
  by_cases hq : q=0
  · subst q
    have h₂ := zero_nested_zero26 (P (6*t+8) (J t (cons true blank)))
    rw [Padd,show 1+(6*t+8)=6*t+9 by omega] at h₂
    exact ⟨_,_,by omega,chain h₁ h₂,.frame (6*t+8) 2 1 (by omega) (by omega) (by omega)⟩
  · let a := (q-1)/2
    let eps := (q-1)%2
    have hqe : q=2*a+1+eps := by dsimp [a,eps]; omega
    have heps : eps≤1 := by dsimp [eps]; omega
    obtain ⟨n,c,hn,h₃,ho⟩ := nested_defect_reduce a eps t heps
    have hc : eps=0 ∨ eps=1 := by omega
    rcases hc with h0|h1
    · have h₂ := nested_odd_triples_core a (nestedPayload t)
      rw [show 2*a+1=q by omega] at h₂
      rw [h0] at h₃
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩
    · have h₂ := nested_even_triples_core a (nestedPayload t)
      rw [show 2*a+2=q by omega] at h₂
      rw [h1] at h₃
      exact ⟨_,c,by omega,chain (chain h₁ h₂) h₃,ho⟩

#print axioms nested_defect_reduce
#print axioms critical_pair_even_reduce

theorem lift_critical_pair_odd_total {c : BB6Coverage.Config} (k q rho t : Nat) (hrho : rho≤1)
    (hkr : k+2*rho=2+(1+2*t)) (hk : 7≤k) (hc : relative c = pairSection k (3*q+1) rho 1) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧
    TerminalOutcome (2*k+3*q+6+3*rho+1) (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := critical_pair_odd_total k q rho t hrho hkr hk
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

theorem lift_critical_pair_even_reduce {c : BB6Coverage.Config} (k q rho t : Nat) (hrho : rho≤1)
    (hkr : k+2*rho=2+2*t) (hc : relative c = pairSection k (3*q+1) rho 1) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧ NestedEvenOutput t (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := critical_pair_even_reduce k q rho t hrho hkr
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

#print axioms lift_critical_pair_odd_total
#print axioms lift_critical_pair_even_reduce
end H215
