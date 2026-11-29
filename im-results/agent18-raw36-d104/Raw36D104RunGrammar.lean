import ClosedGrowth

open BB6Coverage.Agent31Pump
open BB6.Agent29ClosedGrowth

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent18Raw36D104RunGrammar

def table : PartialMachine := fun q b =>
  match q, b with
  | 0, false => some ⟨true, true, 1⟩
  | 0, true  => some ⟨true, false, 3⟩
  | 1, false => some ⟨true, true, 2⟩
  | 1, true  => some ⟨false, true, 1⟩
  | 2, false => some ⟨false, true, 3⟩
  | 2, true  => some ⟨true, true, 5⟩
  | 3, false => some ⟨false, false, 3⟩
  | 3, true  => some ⟨false, false, 4⟩
  | 4, false => some ⟨true, true, 0⟩
  | 4, true  => some ⟨true, false, 4⟩
  | 5, false => none
  | 5, true  => some ⟨false, false, 3⟩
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

theorem epoch_entry : run0 table 542 start = some (epoch 0) := by decide
theorem epoch_step_zero : run0 table 778 (epoch 0) = some (epoch 1) := by decide
theorem epoch_step_one : run0 table 2634 (epoch 1) = some (epoch 2) := by decide

#print axioms epoch_entry
#print axioms epoch_step_zero
#print axioms epoch_step_one

end BB6.Agent18Raw36D104RunGrammar
