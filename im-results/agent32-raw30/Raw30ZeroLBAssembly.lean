import Raw30ZeroLBThreeRefine
namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut BB6.Agent32FastCut
private def childCodes (c : Nat) := FAR.fromCodes [7,24,11,c,13,4,6,24,24,24,24,24]
private theorem tableEq (mv : Move) (c : Nat)
    (h : ∀ s, refine parent (1,true) (some mv) s = childCodes c s) :
    refine parent (1,true) (some mv) = childCodes c := funext h
private theorem eq0LA : refine parent (1,true) (some ⟨false,false,0⟩) = childCodes 0 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide
private theorem eq1LA : refine parent (1,true) (some ⟨true,false,0⟩) = childCodes 2 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide
private theorem eq1RD : refine parent (1,true) (some ⟨true,true,3⟩) = childCodes 15 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide
private theorem eq0LE : refine parent (1,true) (some ⟨false,false,4⟩) = childCodes 16 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide
private theorem eq0RE : refine parent (1,true) (some ⟨false,true,4⟩) = childCodes 17 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide
private theorem eq1LE : refine parent (1,true) (some ⟨true,false,4⟩) = childCodes 18 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide
private theorem eq1RE : refine parent (1,true) (some ⟨true,true,4⟩) = childCodes 19 := by
  apply tableEq
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> decide

/-- Exact handoff: completing the seven literal child covers suffices for the entire parent. -/
theorem cover_of_children
    (h0 : ∀ m, compatible (FAR.fromCodes [7,24,11,0,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h2 : ∀ m, compatible (FAR.fromCodes [7,24,11,2,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h15 : ∀ m, compatible (FAR.fromCodes [7,24,11,15,13,4,6,24,24,24,24,24]) m → WeightedBound 1000 m)
    (h16 : ∀ m, compatible (FAR.fromCodes [7,24,11,16,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h17 : ∀ m, compatible (FAR.fromCodes [7,24,11,17,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h18 : ∀ m, compatible (FAR.fromCodes [7,24,11,18,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h19 : ∀ m, compatible (FAR.fromCodes [7,24,11,19,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (m : Machine) (hm : compatible parent m) : WeightedBound 2000 m := by
  apply refinement_literal 2000 (by decide) _ m hm
  intro mv hmv m' hm'
  simp only [remainingMoves,List.mem_cons,List.not_mem_nil,or_false] at hmv
  rcases hmv with h|h|h|h|h|h|h <;> subst mv
  · rw [eq0LA] at hm'
    exact h0 m' hm'
  · rw [eq1LA] at hm'
    exact h2 m' hm'
  · rw [eq1RD] at hm'
    intro k d hk hd
    exact Nat.le_trans (h15 m' hm' k d hk hd) (by decide)
  · rw [eq0LE] at hm'
    exact h16 m' hm'
  · rw [eq0RE] at hm'
    exact h17 m' hm'
  · rw [eq1LE] at hm'
    exact h18 m' hm'
  · rw [eq1RE] at hm'
    exact h19 m' hm'
#print axioms cover_of_children
end BB6.Agent32Raw30ZeroLB
