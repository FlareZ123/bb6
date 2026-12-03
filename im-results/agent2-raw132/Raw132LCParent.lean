import Raw132E0Parents

namespace BB6.Agent46Raw132LCParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132E0LCParent
set_option maxHeartbeats 0

/-- Exact literal equalities for all ten residual D1 moves. -/
theorem eq_1LA : next ⟨true,false,0⟩ = FAR.fromCodes [7,24,11,24,13,24,17,2,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LB : next ⟨true,false,1⟩ = FAR.fromCodes [7,24,11,24,13,24,17,6,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LD : next ⟨true,false,3⟩ = FAR.fromCodes [7,24,11,24,13,24,17,14,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_0LE : next ⟨false,false,4⟩ = FAR.fromCodes [7,24,11,24,13,24,17,16,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LE : next ⟨true,false,4⟩ = FAR.fromCodes [7,24,11,24,13,24,17,18,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1RE : next ⟨true,true,4⟩ = FAR.fromCodes [7,24,11,24,13,24,17,19,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_0LF : next ⟨false,false,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,20,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_0RF : next ⟨false,true,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,21,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LF : next ⟨true,false,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,22,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1RF : next ⟨true,true,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,23,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

structure D1Covers (B : Nat) : Prop where
  c1LA : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,2,10,24,24,24])
  c1LB : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,6,10,24,24,24])
  c1LD : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,14,10,24,24,24])
  c0LE : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,16,10,24,24,24])
  c1LE : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,18,10,24,24,24])
  c1RE : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,19,10,24,24,24])
  c0LF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,20,10,24,24,24])
  c0RF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,21,10,24,24,24])
  c1LF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,22,10,24,24,24])
  c1RF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,23,10,24,24,24])

theorem cover_from_literal (B : Nat) (hB : 1000 ≤ B) (h : D1Covers B) : Cover (WeightedBound B) p := by
  apply cover_of_children B hB
  intro mv hmv
  simp [openMoves] at hmv
  rcases hmv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [eq_1LA]; exact h.c1LA
  · rw [eq_1LB]; exact h.c1LB
  · rw [eq_1LD]; exact h.c1LD
  · rw [eq_0LE]; exact h.c0LE
  · rw [eq_1LE]; exact h.c1LE
  · rw [eq_1RE]; exact h.c1RE
  · rw [eq_0LF]; exact h.c0LF
  · rw [eq_0RF]; exact h.c0RF
  · rw [eq_1LF]; exact h.c1LF
  · rw [eq_1RF]; exact h.c1RF
#print axioms cover_from_literal
end BB6.Agent46Raw132LCParent
