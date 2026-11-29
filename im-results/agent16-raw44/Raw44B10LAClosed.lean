import Raw44B10LAJoinFurther
import Raw44B10LAC10RAClosedAssembled
import Raw44B10LAC10RDClosedAssembled
import Raw44B10LAC11RAClosedAssembled
import Raw44B10LAC11RCClosedAssembled
import Raw44B10LAC10LEClosedAssembled
import Raw44B10LAC10REClosedAssembled
import Raw44B10LAC11LEClosedAssembled
import Raw44B10LAC11REClosedAssembled

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10LAClosed
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent16Raw44B10LAC1Easy (parent child)

theorem eq_0RA : child (some ⟨false,true,0⟩) = BB6.Agent16Raw44B10LAC10RAClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0RA (B : Nat) (hB : 680 ≤ B) : Cover (WeightedBound B) (child (some ⟨false,true,0⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC10RAClosed.complete m (eq_0RA ▸ hm) k d hk hd) hB

theorem eq_0RD : child (some ⟨false,true,3⟩) = BB6.Agent16Raw44B10LAC10RDClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0RD (B : Nat) (hB : 358 ≤ B) : Cover (WeightedBound B) (child (some ⟨false,true,3⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC10RDClosed.complete m (eq_0RD ▸ hm) k d hk hd) hB

theorem eq_1RA : child (some ⟨true,true,0⟩) = BB6.Agent16Raw44B10LAC11RAClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_1RA (B : Nat) (hB : 309 ≤ B) : Cover (WeightedBound B) (child (some ⟨true,true,0⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC11RAClosed.complete m (eq_1RA ▸ hm) k d hk hd) hB

theorem eq_1RC : child (some ⟨true,true,2⟩) = BB6.Agent16Raw44B10LAC11RCClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_1RC (B : Nat) (hB : 335 ≤ B) : Cover (WeightedBound B) (child (some ⟨true,true,2⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC11RCClosed.complete m (eq_1RC ▸ hm) k d hk hd) hB

theorem eq_0LE : child (some ⟨false,false,4⟩) = BB6.Agent16Raw44B10LAC10LEClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0LE (B : Nat) (hB : 315 ≤ B) : Cover (WeightedBound B) (child (some ⟨false,false,4⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC10LEClosed.complete m (eq_0LE ▸ hm) k d hk hd) hB

theorem eq_0RE : child (some ⟨false,true,4⟩) = BB6.Agent16Raw44B10LAC10REClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0RE (B : Nat) (hB : 7107 ≤ B) : Cover (WeightedBound B) (child (some ⟨false,true,4⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC10REClosed.complete m (eq_0RE ▸ hm) k d hk hd) hB

theorem eq_1LE : child (some ⟨true,false,4⟩) = BB6.Agent16Raw44B10LAC11LEClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_1LE (B : Nat) (hB : 4138 ≤ B) : Cover (WeightedBound B) (child (some ⟨true,false,4⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC11LEClosed.complete m (eq_1LE ▸ hm) k d hk hd) hB

theorem eq_1RE : child (some ⟨true,true,4⟩) = BB6.Agent16Raw44B10LAC11REClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_1RE (B : Nat) (hB : 2082 ≤ B) : Cover (WeightedBound B) (child (some ⟨true,true,4⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10LAC11REClosed.complete m (eq_1RE ▸ hm) k d hk hd) hB

theorem complete (B : Nat) (hB : 7107 ≤ B) : Cover (WeightedBound B) parent :=
  BB6.Agent16Raw44B10LAJoinFurther.complete B (by omega)
    (cover_0RA B (by omega))
    (cover_0RD B (by omega))
    (cover_1RA B (by omega))
    (cover_1RC B (by omega))
    (cover_0LE B (by omega))
    (cover_0RE B (by omega))
    (cover_1LE B (by omega))
    (cover_1RE B (by omega))

theorem complete_cover : Cover (WeightedBound 7107) parent := complete 7107 (by decide)
#print axioms complete_cover
end BB6.Agent16Raw44B10LAClosed
