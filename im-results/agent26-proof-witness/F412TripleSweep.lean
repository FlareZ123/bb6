import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412TripleSweep
open BB6Coverage BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
/-- A1=1RE, E1 missing. Variant false: F0=1RA, B1=1LC;
    variant true: F0=0RB, B1=0RD. -/
def p (slow : Bool) : PartialMachine :=
  refine (refine (fChild (6 : Fin 9) ⟨true,true,4⟩)
    (5,false) (some (if slow then ⟨false,true,1⟩ else ⟨true,true,0⟩)))
    (1,true) (some (if slow then ⟨false,true,3⟩ else ⟨true,false,2⟩))
def I : List Bool := [true,true,false,true,true,false]
def O : List Bool := [false,true,true,true,true,true]
def A : List Bool := [false,true,true]
def Z : List Bool := [false,true,true,true]
def B : List Bool := [true,true,true,true,true]
def three : List Bool := [true,true,false,true,true,false,true,true,false]
def tailWord (slow : Bool) : List Bool := if slow then [true,false,true,true,false] else [true]
def rCost (slow : Bool) : Nat := if slow then 22 else 18
def tCost (slow : Bool) : Nat := if slow then 110 else 44
def lCost (slow : Bool) : Nat := if slow then 8 else 6
def fCost (slow : Bool) : Nat := if slow then 13 else 9
def C (slow : Bool) (n : Nat) : Z0 := ⟨2,[],rep I (n+2) ++ tailWord slow⟩
theorem initial (slow : Bool) (R : List Bool) :
    run0 (p slow) (rCost slow) ⟨2,[],I++R⟩ = some ⟨2,A++Z,R⟩ := by
  cases slow <;> rfl
theorem rightBlock (slow : Bool) (L R : List Bool) :
    run0 (p slow) (rCost slow) ⟨2,A++L,I++R⟩ = some ⟨2,A++O++L,R⟩ := by
  cases slow <;> rfl
theorem turn (slow : Bool) (L : List Bool) :
    run0 (p slow) (tCost slow) ⟨2,A++O++L,tailWord slow⟩ =
      some ⟨2,B++L,three++tailWord slow⟩ := by
  cases slow <;> rfl
theorem leftBlock (slow : Bool) (L R : List Bool) :
    run0 (p slow) (lCost slow) ⟨2,B++O++L,R⟩ = some ⟨2,B++L,I++R⟩ := by
  cases slow <;> rfl
theorem finish (slow : Bool) (R : List Bool) :
    run0 (p slow) (fCost slow) ⟨2,B++Z,R⟩ = some ⟨2,[],three++R⟩ := by
  cases slow <;> rfl
theorem three_comm (n : Nat) : three ++ rep I n = rep I n ++ three := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : three ++ I = I ++ three := rfl
    change three ++ (I ++ rep I n) = (I ++ rep I n) ++ three
    rw [← List.append_assoc three I _, h, List.append_assoc I three _, ih, List.append_assoc]
theorem three_twice : three ++ three = rep I 3 := rfl
theorem rep_add (m n : Nat) : rep I m ++ rep I n = rep I (m+n) := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [Nat.succ_add]
    change (I ++ rep I m) ++ rep I n = I ++ rep I (m+n)
    rw [List.append_assoc, ih]
theorem growth (slow : Bool) (n : Nat) :
    run0 (p slow) ((rCost slow+lCost slow)*n + (2*rCost slow+tCost slow+fCost slow))
      (C slow n) = some (C slow (n+1)) := by
  have h1 : run0 (p slow) (rCost slow) (C slow n) =
      some ⟨2,A++Z,rep I (n+1)++tailWord slow⟩ := by
    simpa only [C,rep,List.append_assoc] using initial slow (rep I (n+1)++tailWord slow)
  have h2 := sweepR (p slow) 2 A [] I O (rCost slow)
    (by intro L R; simpa only [List.nil_append] using rightBlock slow L R) (n+1) Z (tailWord slow)
  have h2' : run0 (p slow) (rCost slow*(n+1)) ⟨2,A++Z,rep I (n+1)++tailWord slow⟩ =
      some ⟨2,A++O++(rep O n++Z),tailWord slow⟩ := by
    simpa only [List.nil_append,rep,List.append_assoc] using h2
  have h3 := turn slow (rep O n++Z)
  have h4 := sweepL (p slow) 2 B [] O I (lCost slow)
    (by intro L R; simpa only [List.nil_append] using leftBlock slow L R) n Z (three++tailWord slow)
  have h4' : run0 (p slow) (lCost slow*n) ⟨2,B++(rep O n++Z),three++tailWord slow⟩ =
      some ⟨2,B++Z,rep I n++(three++tailWord slow)⟩ := by
    simpa only [List.nil_append,List.append_assoc] using h4
  have h5 := finish slow (rep I n++(three++tailWord slow))
  rw [← List.append_assoc three (rep I n) (three++tailWord slow),three_comm n,
    List.append_assoc (rep I n) three (three++tailWord slow),← List.append_assoc three three (tailWord slow),three_twice] at h5
  have h5' : run0 (p slow) (fCost slow) ⟨2,B++Z,rep I n++(three++tailWord slow)⟩ =
      some (C slow (n+1)) := by
    have h : rep I n ++ (rep I 3 ++ tailWord slow) = rep I (n+3) ++ tailWord slow := by
      rw [← List.append_assoc, rep_add]
    rw [h] at h5
    exact h5
  have H := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5'
  have ht : rCost slow + rCost slow*(n+1) + tCost slow + lCost slow*n + fCost slow =
      (rCost slow+lCost slow)*n + (2*rCost slow+tCost slow+fCost slow) := by
    cases slow <;> simp [rCost,lCost,tCost,fCost] <;> omega
  rw [ht] at H
  exact H
theorem entrySlow : run0 (p true) 168 ⟨0,[],[]⟩ = some (C true 0) := by decide
theorem entryFast : run0 (p false) 205 ⟨0,[],[]⟩ = some (C false 1) := by decide
theorem never (slow : Bool) (m : Machine) (hm : compatible (p slow) m) :
    NeverHalts m := by
  cases slow
  · apply never_of_growth (p false) (fun n => C false (n+1)) 205
      (fun n => 24*(n+1)+89) entryFast _ _ m hm
    · intro n; omega
    · intro n
      have h := growth false (n+1)
      simpa only [rCost,lCost,tCost,fCost,Nat.reduceAdd,Nat.reduceMul] using h
  · apply never_of_growth (p true) (C true) 168
      (fun n => 30*n+167) entrySlow _ _ m hm
    · intro n; omega
    · intro n
      exact growth true n
theorem cover (slow : Bool) (bound : Nat) (m : Machine)
    (hm : compatible (p slow) m) : WeightedBound bound m :=
  weighted_never bound m (never slow m hm)
#print axioms growth
#print axioms entrySlow
#print axioms entryFast
#print axioms never
#print axioms cover
end BB6.Agent26F412TripleSweep
