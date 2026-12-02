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
    zeros (a + 4) = [false, false, false, false] ++ zeros a := by
  rfl

theorem zeros_three (a : Nat) :
    zeros (a + 3) = [false, false, false] ++ zeros a := by
  rfl

theorem zeros_two (a : Nat) :
    zeros (a + 2) = [false, false] ++ zeros a := by
  rfl

/-- Encode zero-run lengths between successive one markers. -/
def gapWord : List Nat → List Bool
  | [] => []
  | a :: tail => zeros a ++ (true :: gapWord tail)

/-- A-state counter configuration: scanned blank, one immediately to the left. -/
def counterConfig (g : List Nat) : Z0 := ⟨0, [false, true], gapWord g⟩

def child0 (g : List Nat) : List Nat :=
  match g with
  | [] => []
  | a :: tail => (a + 4) :: tail

def child1 (g : List Nat) : List Nat :=
  match g with
  | [] => []
  | a :: tail => 0 :: (a + 3) :: tail

def child2 (g : List Nat) : List Nat :=
  match g with
  | [] => []
  | a :: tail => 1 :: (a + 2) :: tail

def digitCode0 : List Bool := [false, false, false, false]
def digitCode1 : List Bool := [true, false, false, false]
def digitCode2 : List Bool := [false, true, false, false]

theorem gapWord_child0 (a : Nat) (tail : List Nat) :
    gapWord (child0 (a :: tail)) = digitCode0 ++ gapWord (a :: tail) := by
  simp [gapWord, child0, digitCode0, zeros, rep, zeros_four, List.append_assoc]

theorem gapWord_child1 (a : Nat) (tail : List Nat) :
    gapWord (child1 (a :: tail)) = digitCode1 ++ gapWord (a :: tail) := by
  simp [gapWord, child1, digitCode1, zeros, rep, zeros_three, List.append_assoc]

theorem gapWord_child2 (a : Nat) (tail : List Nat) :
    gapWord (child2 (a :: tail)) = digitCode2 ++ gapWord (a :: tail) := by
  simp [gapWord, child2, digitCode2, zeros, rep, zeros_two, List.append_assoc]

#eval run0 table 10 (counterConfig [8])
#eval counterConfig [0, 7]
#eval run0 table 12 (counterConfig [0, 7])
#eval counterConfig [1, 6]
def counterConfigWith (L g : List _) := counterConfig g

#eval run0 table 10 (⟨0, [false, true, true], gapWord [8]⟩ : Z0)
#eval run0 table 12 (⟨0, [false, true, true], gapWord [0, 7]⟩ : Z0)

/-- First local digit transition in the ternary gap counter. -/
theorem child01 (a : Nat) (tail : List Nat) :
    run0 table 10 (counterConfig (child0 (a :: tail))) =
      some (counterConfig (child1 (a :: tail))) := by
  rfl

/-- Second local digit transition in the ternary gap counter. -/
theorem child12 (a : Nat) (tail : List Nat) :
    run0 table 12 (counterConfig (child1 (a :: tail))) =
      some (counterConfig (child2 (a :: tail))) := by
  rfl

/-- The two fixed-cost child transitions, uniformly in the untouched suffix. -/
theorem childTransitions (a : Nat) (tail : List Nat) :
    run0 table 10 (counterConfig (child0 (a :: tail))) =
      some (counterConfig (child1 (a :: tail))) ∧
    run0 table 12 (counterConfig (child1 (a :: tail))) =
      some (counterConfig (child2 (a :: tail))) := by
  exact ⟨child01 a tail, child12 a tail⟩

#print axioms childTransitions

end BB6.Agent29D116TernaryCounter
