import Agent46CanonicalCut
import Raw132LDLE21_44_11861
import Raw132LDLE4516
import Raw132LDLE4517_4518
import Raw132LDExactPair

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 1LE/21: 1RB0LA1RC---0RD0RF0RE0LA1LD1LE---0RD -/
theorem eq_21 : BB6.Agent20Raw132LDLECarry.table .r21 = FAR.fromCodes [7,0,11,24,13,21,17,0,14,18,24,13] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_21 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,21,17,0,14,18,24,13]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLECarry.table .r21) m := by rw [eq_21]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLECarry.never .r21 m h)
#print axioms cover_21

/-- 1LE/44: 1RB0LA1RC0RC0RD1RF0RE0LA1LD1LE---0LB -/
theorem eq_44 : BB6.Agent20Raw132LDLECarry.table .r44 = FAR.fromCodes [7,0,11,9,13,23,17,0,14,18,24,4] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_44 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,9,13,23,17,0,14,18,24,4]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLECarry.table .r44) m := by rw [eq_44]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLECarry.never .r44 m h)
#print axioms cover_44

/-- 1LE/4516: 1RB1LF1RC1LA0RD---0RE1RA1LD1LE1RC0LF -/
theorem eq_4516 : BB6.Agent20Raw132LDLE4516.table = FAR.fromCodes [7,22,11,2,13,24,17,3,14,18,11,20] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_4516 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,2,13,24,17,3,14,18,11,20]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLE4516.table) m := by rw [eq_4516]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLE4516.never m h)
#print axioms cover_4516

/-- 1LE/4517: 1RB1LF1RC0RD0RD---0RE1RA1LD1LE1RC0LF -/
theorem eq_4517 : BB6.Agent20Raw132LDLEPair.table false = FAR.fromCodes [7,22,11,13,13,24,17,3,14,18,11,20] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_4517 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,13,13,24,17,3,14,18,11,20]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLEPair.table false) m := by rw [eq_4517]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLEPair.never false m h)
#print axioms cover_4517

/-- 1LE/4518: 1RB1LF1RC0RF0RD---0RE1RA1LD1LE1RC0LF -/
theorem eq_4518 : BB6.Agent20Raw132LDLEPair.table true = FAR.fromCodes [7,22,11,21,13,24,17,3,14,18,11,20] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_4518 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,21,13,24,17,3,14,18,11,20]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLEPair.table true) m := by rw [eq_4518]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLEPair.never true m h)
#print axioms cover_4518

/-- 1LE/10147: 1RB0LA1RC---0RD0RA0RE0LF1LD1LE0RB0LA -/
theorem cover_10147 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,20,14,18,5,0]) :=
  BB6.Agent2Raw132LDExactPair.cover10147 B
#print axioms cover_10147

/-- 1LE/11861: 1RB0RD1RC---0RD0RA0RE0LF1LD1LE1RB0LF -/
theorem eq_11861 : BB6.Agent20Raw132LDLECarry.table .r11861 = FAR.fromCodes [7,13,11,24,13,1,17,20,14,18,7,20] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_11861 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,13,11,24,13,1,17,20,14,18,7,20]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLECarry.table .r11861) m := by rw [eq_11861]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLECarry.never .r11861 m h)
#print axioms cover_11861

end BB6.Agent2Raw132LDLiteralBank
