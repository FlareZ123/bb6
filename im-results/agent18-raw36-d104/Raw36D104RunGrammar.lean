import ClosedGrowth

open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent29ClosedGrowth

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent18Raw36D104RunGrammar

def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true  => some (some ⟨true, false, 3⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true  => some (some ⟨false, true, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true  => some (some ⟨true, true, 5⟩)
  | 3, false => some (some ⟨false, false, 3⟩)
  | 3, true  => some (some ⟨false, false, 4⟩)
  | 4, false => some (some ⟨true, true, 0⟩)
  | 4, true  => some (some ⟨true, false, 4⟩)
  | 5, false => some none
  | 5, true  => some (some ⟨false, false, 3⟩)
  | _, _ => none

def Q : List Bool := [true, true, true, true, true, false]
def suffix0 : List Bool := [true, true, true, false, true, true, false, true, true, false, false, false]
def suffix1 : List Bool := [true, true, true, true, true, true, true, true, true, true, false, false, false]

def bcount : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * bcount k + 1 + k % 2

def suffix (k : Nat) : List Bool := if k % 2 = 0 then suffix0 else suffix1

def epoch (k : Nat) : Z0 :=
  ⟨4, [true], List.replicate (7 + 2 * k) true ++ [false] ++ rep Q (bcount k) ++ suffix k⟩

def start : Z0 := ⟨0, [], []⟩

theorem epoch_entry : run0 table 542 start = some (epoch 0) := by rfl
theorem epoch_step_zero : run0 table 778 (epoch 0) = some (epoch 1) := by rfl
theorem epoch_step_one : run0 table 2634 (epoch 1) = some (epoch 2) := by rfl

/-
The D104 trajectory has two exact six-cell gliders on the period-6 runway.
These are one-block transfer identities; the arbitrary tails are essential.
The generic sweep lemmas below turn them into all-repetition pumping rules.
-/

def P : List Bool := [false, true, true, true, true, true]
def rightLp : List Bool :=
  [false, true, true, true, true, false, true, true, true, true, true,
   false, true, true, true, true, true, false, true, true, true]
def rightRp : List Bool :=
  [true, false, false, true, true, true, false, true, true,
   true, true, true, false, true, true, true, true, true]
def rightO : List Bool := [true, true, false, true, true, true]

def leftLp : List Bool := [true, true]
def leftO : List Bool := [true, true, true, true, false, true]

/-- The rightward A-glider consumes one phase-P block and deposits its
    six-cell image on the left, preserving arbitrary remote tails. -/
theorem rightGliderOne (L R : List Bool) :
    run0 table 18 ⟨0, rightLp ++ L, rightRp ++ P ++ R⟩ =
      some ⟨0, rightLp ++ rightO ++ L, rightRp ++ R⟩ := by
  rfl

/-- Pump the rightward glider through any finite P-runway. -/
theorem rightGliderSweep (n : Nat) (L R : List Bool) :
    run0 table (18 * n) ⟨0, rightLp ++ L, rightRp ++ rep P n ++ R⟩ =
      some ⟨0, rightLp ++ rep rightO n ++ L, rightRp ++ R⟩ :=
  sweepR table 0 rightLp rightRp P rightO 18 rightGliderOne n L R

/-- The leftward A-glider consumes one Q block and deposits its
    six-cell image on the right, preserving arbitrary remote tails. -/
theorem leftGliderOne (L R : List Bool) :
    run0 table 8 ⟨0, leftLp ++ Q ++ L, R⟩ =
      some ⟨0, leftLp ++ L, leftO ++ R⟩ := by
  rfl

/-- Pump the leftward glider through any finite Q-runway. -/
theorem leftGliderSweep (n : Nat) (L R : List Bool) :
    run0 table (8 * n) ⟨0, leftLp ++ rep Q n ++ L, R⟩ =
      some ⟨0, leftLp ++ L, rep leftO n ++ R⟩ := by
  simpa only [List.nil_append] using
    (sweepL table 0 leftLp [] Q leftO 8 leftGliderOne n L R)

#print axioms epoch_entry
#print axioms epoch_step_zero
#print axioms epoch_step_one
#print axioms rightGliderOne
#print axioms rightGliderSweep
#print axioms leftGliderOne
#print axioms leftGliderSweep

end BB6.Agent18Raw36D104RunGrammar
