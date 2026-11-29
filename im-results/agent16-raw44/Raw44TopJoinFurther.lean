import Raw44TopJoin
import Raw44B10RDClosedAssembled
import Raw44B11RCClosedAssembled

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44TopJoinFurther
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent16Raw44Top (parent child)

private theorem eq_0RD : child (some ⟨false,true,3⟩) = BB6.Agent16Raw44B10RDClosed.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

private theorem eq_1RC : child (some ⟨true,true,2⟩) = BB6.Agent16Raw44B11RCClosed.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0RD (B : Nat) (hB : 245 ≤ B) : Cover (WeightedBound B) (child (some ⟨false,true,3⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B10RDClosed.complete m (eq_0RD ▸ hm) k d hk hd) hB

theorem cover_1RC (B : Nat) (hB : 119 ≤ B) : Cover (WeightedBound B) (child (some ⟨true,true,2⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B11RCClosed.complete m (eq_1RC ▸ hm) k d hk hd) hB

def pending : List Move := (BB6.Agent16Raw44TopJoin.pending.erase ⟨false,true,3⟩).erase ⟨true,true,2⟩
theorem pending_count : pending.length = 12 := by decide +kernel
theorem pending_distinct : pending.Nodup := by decide +kernel

theorem complete (B : Nat) (hB : 389 ≤ B)
    (h : ∀ v ∈ pending, Cover (WeightedBound B) (child (some v))) :
    Cover (WeightedBound B) parent := by
  apply BB6.Agent16Raw44TopJoin.complete B hB
  apply BB6.Agent16Raw44TopJoin.consume B _ ⟨false,true,3⟩ (cover_0RD B (by omega))
  apply BB6.Agent16Raw44TopJoin.consume B _ ⟨true,true,2⟩ (cover_1RC B (by omega))
  exact h

#print axioms complete
#print axioms cover_0RD
#print axioms cover_1RC
end BB6.Agent16Raw44TopJoinFurther
