import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116TernaryCounter
open BB6Coverage BB6Coverage.Agent31Pump Lean

/-- Representative of the six residual F1-hole ternary-counter tables:
A1=0LC, B1=1RB. -/
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true  => some (some ⟨false, false, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true  => some (some ⟨true, true, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true  => some (some ⟨true, true, 5⟩)
  | 3, false => some (some ⟨false, false, 3⟩)
  | 3, true  => some (some ⟨true, false, 4⟩)
  | 4, false => some (some ⟨false, true, 5⟩)
  | 4, true  => some (some ⟨false, false, 4⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | 5, true  => none
  | _, _ => none

def zeros (n : Nat) : List Bool := rep [false] n

theorem zeros_four (a : Nat) :
    zeros (4 + a) = [false, false, false, false] ++ zeros a := by
  rfl

theorem zeros_two (a : Nat) :
    zeros (2 + a) = [false, false] ++ zeros a := by
  rfl

theorem zeros_one (a : Nat) :
    zeros (1 + a) = [false] ++ zeros a := by
  rfl

/-- Encode a list of zero-run lengths between successive one markers. -/
def gapWord : List Nat → List Bool
  | [] => []
  | a :: tail => zeros a ++ (true :: gapWord tail)

def counterConfig (g : List Nat) : Z0 := ⟨0, [true], gapWord g⟩

def child0 (g : List Nat) : List Nat :=
  match g with
  | [] => []
  | a :: tail => (4 + a) :: tail

def child1 (g : List Nat) : List Nat :=
  match g with
  | [] => []
  | a :: tail => 1 :: (2 + a) :: tail

def child2 (g : List Nat) : List Nat :=
  match g with
  | [] => []
  | a :: tail => 2 :: (1 + a) :: tail

/-- First local digit transition in the ternary gap counter. -/
theorem child01 (a : Nat) (tail : List Nat) :
    run0 table 10 (counterConfig (child0 (a :: tail))) =
      some (counterConfig (child1 (a :: tail))) := by
  simp [run0, step0, table, move0, counterConfig, child0, child1,
    gapWord, zeros, rep, zeros_four, zeros_two, zeros_one,
    List.append_assoc]

/-- Second local digit transition in the ternary gap counter. -/
theorem child12 (a : Nat) (tail : List Nat) :
    run0 table 12 (counterConfig (child1 (a :: tail))) =
      some (counterConfig (child2 (a :: tail))) := by
  simp [run0, step0, table, move0, counterConfig, child1, child2,
    gapWord, zeros, rep, zeros_four, zeros_two, zeros_one,
    List.append_assoc]

/-- The two fixed-cost child transitions, uniformly in the untouched suffix. -/
theorem childTransitions (a : Nat) (tail : List Nat) :
    run0 table 10 (counterConfig (child0 (a :: tail))) =
      some (counterConfig (child1 (a :: tail))) ∧
    run0 table 12 (counterConfig (child1 (a :: tail))) =
      some (counterConfig (child2 (a :: tail))) := by
  exact ⟨child01 a tail, child12 a tail⟩

#print axioms childTransitions

end BB6.Agent29D116TernaryCounter
