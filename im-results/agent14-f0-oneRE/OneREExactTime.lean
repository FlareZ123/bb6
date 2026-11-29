import OneRECounter

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent14F0OneRE
open BB6Coverage BB6Coverage.Agent31Pump

theorem aCarryExact (k : Nat) (L R : List Bool) : run0 ctr (84+12*k) (A1 (rep O k++Z++L) R) = some (A0 (rep Z k++O++L) R) := by
  have h1 := aEnter (rep O k++Z++L) R
  have h2 := dscan k 6 (Z++L) (SA++R)
  have h3 := turnA k L R
  have h4 := fscan (k+1) 1 (O++L) (SA++R)
  have h5 := aFinish (rep Z k++O++L) R
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h1234 := join0 h123 h4
  simp only [List.append_assoc]
  have h := join0 h1234 (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5)
  rw [show 31+9*k+6+3*(k+1)+44=84+12*k by omega] at h
  exact h

theorem bCarryExact (k : Nat) (L R : List Bool) : run0 ctr (80+12*k) (B (rep O k++Z++L) R) = some (B (rep Z k++O++L) R) := by
  have h1 := bEnter (rep O k++Z++L) R
  have h2 := dscan k 7 (Z++L) (SB++R)
  have h3 := turnB k L R
  have h4 := fscan (k+1) 2 (O++L) (SB++R)
  have h5 := bFinish (rep Z k++O++L) R
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h1234 := join0 h123 h4
  simp only [List.append_assoc]
  have h := join0 h1234 (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5)
  rw [show 33+9*k+6+3*(k+1)+38=80+12*k by omega] at h
  exact h

theorem aOverflowExact (k : Nat) (R : List Bool) : run0 ctr (108+12*k) (A1 (rep O k++Q) R) = some (B (rep Z k++Q) R) := by
  have h1 := aEnter (rep O k++Q) R
  have h2 := dscan k 6 Q (SA++R)
  have h3 := over k 6 (by decide) (SA++R)
  have h4 := fscan (k+2) 0 Q (SA++R)
  have h5 := aOverFinish (rep Z k++Q) R
  rw [show 3*(k+2)+0=3*k+6 by omega] at h4
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5)
  rw [show 31+9*k+26+3*(k+2)+45=108+12*k by omega] at h
  exact h

theorem bOverflowExact (k : Nat) (R : List Bool) : run0 ctr (117+12*k) (B (rep O k++Q) R) = some (C (rep Z (k+1)++Q) (false::R)) := by
  have h1 := bEnter (rep O k++Q) R
  have h2 := dscan k 7 Q (SB++R)
  have h3 := over k 7 (by decide) (SB++R)
  have h4 := fscan (k+2) 1 Q (SB++R)
  have h5 := bOverFinish (rep Z (k+1)++Q) R
  rw [show 3*(k+2)+1=3*k+7 by omega] at h4
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) (by simpa only [rep,List.append_assoc,ones,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,SA,SB] using h5)
  rw [show 33+9*k+26+3*(k+2)+52=117+12*k by omega] at h
  exact h

def aCost : Nat → Nat
  | 0 => 88
  | n+1 => aCost n + (84+12*(n+1)) + aCost n

def bCost : Nat → Nat
  | 0 => 0
  | n+1 => bCost n + (80+12*n) + bCost n

def firstCost : Nat → Nat
  | 0 => 0
  | n+1 => firstCost n + (84+12*(n+1)) + aCost n

theorem aCost_formula (n : Nat) : aCost n + 12*(n+1)+96 = 98*2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [aCost, Nat.pow_succ]
    omega

theorem bCost_formula (n : Nat) : bCost n + 12*n+92 = 92*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [bCost, Nat.pow_succ]
    omega

theorem firstCost_formula (n : Nat) : firstCost n + 88 = aCost n := by
  induction n with
  | zero => decide
  | succ n ih => rw [firstCost,aCost]; omega

theorem aCycleExact (n : Nat) (L R : List Bool) : run0 ctr (aCost n) (A0 (rep Z (n+1)++L) R) = some (A1 (rep O (n+1)++L) R) := by
  induction n generalizing L with
  | zero => simpa only [aCost,rep,List.append_nil] using aEven L R
  | succ n ih =>
    have h1 := ih (Z++L)
    have h2 := aCarryExact (n+1) L R
    have h3 := ih (O++L)
    simp only [List.append_assoc] at h1 h2 h3
    have h := join0 (join0 h1 h2) h3
    simpa only [aCost,rep_end] using h

theorem aAfterFirstExact (n : Nat) (L R : List Bool) : run0 ctr (firstCost n) (A1 (O++rep Z n++L) R) = some (A1 (rep O (n+1)++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++L)
    have h2 := aCarryExact (n+1) L R
    have h3 := aCycleExact n (O++L) R
    simp only [List.append_assoc] at h1 h2 h3
    have h := join0 (join0 h1 h2) h3
    simpa only [firstCost,List.append_assoc,rep_end] using h

theorem bCycleExact (n : Nat) (L R : List Bool) : run0 ctr (bCost n) (B (rep Z n++L) R) = some (B (rep O n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++L)
    have h2 := bCarryExact n L R
    have h3 := ih (O++L)
    simp only [List.append_assoc] at h1 h2 h3
    have h := join0 (join0 h1 h2) h3
    simpa only [bCost,rep_end] using h

theorem advance_exact (n : Nat) (R : List Bool) :
    run0 ctr (190*2^(n+1)+35) (C (rep Z (n+1)++Q) R) = some (C (rep Z (n+2)++Q) (false::R)) := by
  have h1 := cEnter (rep Z n++Q) R
  have h2 := aAfterFirstExact n Q R
  have h3 := aOverflowExact (n+1) R
  have h4 := bCycleExact (n+1) Q R
  have h5 := bOverflowExact (n+1) R
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have ha := aCost_formula n
  have hb := bCost_formula (n+1)
  have hf := firstCost_formula n
  have he : 86+firstCost n+(108+12*(n+1))+bCost (n+1)+(117+12*(n+1)) = 190*2^(n+1)+35 := by omega
  rw [he] at h
  simpa only [rep,List.append_assoc] using h

theorem growth_exact (n : Nat) :
    run0 ctr (190*2^(n+6)+35) (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.cons_append,List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using advance_exact (n+5) (rep [false] n++X)

theorem family_exact (n : Nat) :
    run0 ctr (12160*2^n+269+35*n) ⟨0,[],[]⟩ = some (family n) := by
  induction n with
  | zero => exact seed
  | succ n ih =>
    have h := join0 ih (growth_exact n)
    have eq : 12160*2^n+269+35*n+(190*2^(n+6)+35) = 12160*2^(n+1)+269+35*(n+1) := by
      rw [Nat.pow_add 2 n 6,Nat.pow_succ]
      omega
    rw [eq] at h
    exact h

#print axioms advance_exact
#print axioms family_exact
end BB6.Agent14F0OneRE
