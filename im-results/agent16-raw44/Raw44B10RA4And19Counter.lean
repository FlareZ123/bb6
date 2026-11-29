import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA4And19
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

-- Residuals 4 and 19 differ only in A1=0LA/0LB.
-- E0 is never queried. Right-side blocks 111 and 011 encode low-first
-- binary digits 0 and 1, respectively. Overflow adds a new zero digit.
def table (b : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,if b then 1 else 0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def zeroDigit : List Bool := [true,true,true]
def oneDigit : List Bool := [false,true,true]
def z3 : List Bool := [false,false,false]
def E (R : List Bool) : Z0 := ⟨4,[true,false,true,true],R⟩
def fin (b : Bool) : Nat := if b then 10 else 8

theorem entry (b : Bool) :
    run0 (table b) (if b then 13 else 11) ⟨0,[],[]⟩ = some (E []) := by
  cases b <;> decide

theorem right3 (b : Bool) (L R : List Bool) :
    run0 (table b) 3 ⟨4,[true]++L,oneDigit++R⟩ =
      some ⟨4,[true]++z3++L,R⟩ := by cases b <;> rfl

theorem turnZero (b : Bool) (L R : List Bool) :
    run0 (table b) 2 ⟨4,[true]++L,zeroDigit++R⟩ =
      some ⟨3,[false]++L,oneDigit++R⟩ := by cases b <;> rfl

theorem turnEnd (b : Bool) (L : List Bool) :
    run0 (table b) 3 ⟨4,[true]++L,[]⟩ =
      some ⟨3,[false,false,false,false]++L,[]⟩ := by cases b <;> rfl

theorem left3 (b : Bool) (P : List Bool) (L R : List Bool)
    (h : P = [false] ∨ P = [false,false,false,false]) :
    run0 (table b) 3 ⟨3,P++z3++L,R⟩ =
      some ⟨3,P++L,zeroDigit++R⟩ := by
  rcases h with rfl|rfl <;> cases b <;> rfl

theorem finishZero (b : Bool) (R : List Bool) :
    run0 (table b) (fin b) ⟨3,[false,false,true,true],R⟩ = some (E R) := by
  cases b <;> rfl

theorem finishEnd (b : Bool) (R : List Bool) :
    run0 (table b) (fin b+3) ⟨3,[false,false,false,false,false,true,true],R⟩ =
      some (E (zeroDigit++R)) := by cases b <;> rfl

theorem carry (b : Bool) (n : Nat) (R : List Bool) :
    run0 (table b) (6*n+2+fin b) (E (rep oneDigit n++zeroDigit++R)) =
      some (E (rep zeroDigit n++oneDigit++R)) := by
  have h1 := sweepR (table b) 4 [true] [] oneDigit z3 3 (right3 b)
    n [false,true,true] (zeroDigit++R)
  have h2 := turnZero b (rep z3 n++[false,true,true]) R
  have h3 := sweepL (table b) 3 [false] [] z3 zeroDigit 3
    (fun L R => left3 b [false] L R (Or.inl rfl))
    n [false,true,true] (oneDigit++R)
  have h4 := finishZero b (rep zeroDigit n++oneDigit++R)
  simp only [List.nil_append,List.append_assoc] at h1 h2 h3 h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 6*n+2+fin b = 3*n+2+3*n+fin b by omega]
  simpa only [E,List.append_assoc] using H

theorem overflow (b : Bool) (n : Nat) :
    run0 (table b) (6*n+6+fin b) (E (rep oneDigit n)) =
      some (E (rep zeroDigit (n+1))) := by
  have h1 := sweepR (table b) 4 [true] [] oneDigit z3 3 (right3 b)
    n [false,true,true] []
  have h2 := turnEnd b (rep z3 n++[false,true,true])
  have h3 := sweepL (table b) 3 [false,false,false,false] [] z3 zeroDigit 3
    (fun L R => left3 b [false,false,false,false] L R (Or.inr rfl))
    n [false,true,true] []
  have h4 := finishEnd b (rep zeroDigit n)
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h1 h2 h3
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 6*n+6+fin b = 3*n+3+3*n+(fin b+3) by omega]
  simpa only [E,rep] using H

def fillClock (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => fillClock b n+(6*n+2+fin b)+fillClock b n

-- Arbitrary high tail is untouched while all n low digits go from zero to one.
theorem fill (b : Bool) (n : Nat) (R : List Bool) :
    run0 (table b) (fillClock b n) (E (rep zeroDigit n++R)) =
      some (E (rep oneDigit n++R)) := by
  induction n generalizing R with
  | zero => simp [fillClock,run0,rep]
  | succ n ih =>
    have h1 := ih (zeroDigit++R)
    have h2 := carry b n R
    have h3 := ih (oneDigit++R)
    simp only [List.append_assoc] at h2
    have H := join0 (join0 h1 h2) h3
    have hzero : rep zeroDigit n++(zeroDigit++R) = rep zeroDigit (n+1)++R := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    have hone : rep oneDigit n++(oneDigit++R) = rep oneDigit (n+1)++R := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [hzero,hone] at H
    exact H

def clock (b : Bool) (n : Nat) := fillClock b n+(6*n+6+fin b)

theorem growth (b : Bool) (n : Nat) :
    run0 (table b) (clock b n) (E (rep zeroDigit n)) =
      some (E (rep zeroDigit (n+1))) := by
  have h := fill b n []
  simp only [List.append_nil] at h
  exact join0 h (overflow b n)

theorem never (b : Bool) (m : Machine) (hm : compatible (table b) m) : NeverHalts m :=
  never_of_growth (table b) (fun n => E (rep zeroDigit n))
    (if b then 13 else 11) (clock b) (entry b)
    (by intro n; unfold clock; omega) (growth b) m hm

theorem never4 (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never false m hm
theorem never19 (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never true m hm

theorem cover (b : Bool) (B : Nat) : Cover (WeightedBound B) (table b) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never b m hm)

#print axioms carry
#print axioms growth
#print axioms never4
#print axioms never19
#print axioms cover
end BB6.Agent16Raw44B10RA4And19
