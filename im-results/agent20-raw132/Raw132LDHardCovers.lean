import Agent46CanonicalCut
import Raw132LDLB4929
import Raw132LDLE4516
import Raw132LDLE4517_4518
import Raw132LDLE21_44_11861
import Raw132LDRF2009

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20Raw132LDHardCovers
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- Exact finite table equalities connect the eight macro certificates to
    the packed source generator. No quotient or guessed relabeling enters
    these adapters. All bounds B are admissible since these leaves never halt. -/

theorem eq_4929 : BB6.Agent20Raw132LDLB4929.table = FAR.fromCodes [7,18,11,4,13,23,17,24,14,6,2,11] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_4929 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,18,11,4,13,23,17,24,14,6,2,11]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLB4929.table) m := by rw [eq_4929]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLB4929.never m h)
#print axioms cover_4929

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

theorem eq_2009 : BB6.Agent20Raw132LDRF2009.table = FAR.fromCodes [7,0,11,2,13,15,17,24,14,23,4,3] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_2009 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,2,13,15,17,24,14,23,4,3]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDRF2009.table) m := by rw [eq_2009]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDRF2009.never m h)
#print axioms cover_2009

end BB6.Agent20Raw132LDHardCovers
