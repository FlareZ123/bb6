import Raw44B10LAJoin
import Raw44B10LAC11RBClosedAssembled
import Raw44B10LAC11LAClosedAssembled
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10LAJoinFurther
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent16Raw44B10LAC1Easy (parent child)

theorem eq_1RB : child (some ⟨true,true,1⟩) = BB6.Agent16Raw44B10LAC11RBClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem eq_1LA : child (some ⟨true,false,0⟩) = BB6.Agent16Raw44B10LAC11LAClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

/-- The 25 physical C1 choices reduce to only eight remaining representative
    Covers, conditional on a bound at least 174. -/
theorem complete (B : Nat) (hB : 174 ≤ B)
    (h0RA : Cover (WeightedBound B) (child (some ⟨false,true,0⟩)))
    (h0RD : Cover (WeightedBound B) (child (some ⟨false,true,3⟩)))
    (h1RA : Cover (WeightedBound B) (child (some ⟨true,true,0⟩)))
    (h1RC : Cover (WeightedBound B) (child (some ⟨true,true,2⟩)))
    (h0LE : Cover (WeightedBound B) (child (some ⟨false,false,4⟩)))
    (h0RE : Cover (WeightedBound B) (child (some ⟨false,true,4⟩)))
    (h1LE : Cover (WeightedBound B) (child (some ⟨true,false,4⟩)))
    (h1RE : Cover (WeightedBound B) (child (some ⟨true,true,4⟩)))
    : Cover (WeightedBound B) parent := by
  have h1LA : Cover (WeightedBound B) (child (some ⟨true,false,0⟩)) := by
    apply Cover.leaf _
    intro m hm k d hk hd
    exact Nat.le_trans (BB6.Agent16Raw44B10LAC11LAClosed.complete m (eq_1LA ▸ hm) k d hk hd) hB
  have h1RB : Cover (WeightedBound B) (child (some ⟨true,true,1⟩)) := by
    apply Cover.leaf _
    intro m hm k d hk hd
    exact Nat.le_trans (BB6.Agent16Raw44B10LAC11RBClosed.complete m (eq_1RB ▸ hm) k d hk hd) (by change 130 ≤ B; omega)
  exact BB6.Agent16Raw44B10LAJoin.complete B (by omega) h0RA h0RD h1LA h1RA h1RB h1RC h0LE h0RE h1LE h1RE

#print axioms complete
end BB6.Agent16Raw44B10LAJoinFurther
