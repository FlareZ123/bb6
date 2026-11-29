import Raw44TopJoinFurther
import Raw44B10LAClosed
import Raw44B10RBClosedAssembled
import Raw44B1RCClosed

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44TopJoinB10LA
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent16Raw44Top (parent child)

/-- The B1=0LA top-level outcome is exactly the six-hole parent handled by
    the completed 25-way B10LA classification. -/
theorem eq_0LA :
    child (some ⟨false,false,0⟩) = BB6.Agent16Raw44B10LAC1Easy.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0LA (B : Nat) (hB : 7107 ≤ B) :
    Cover (WeightedBound B) (child (some ⟨false,false,0⟩)) := by
  rw [eq_0LA]
  exact BB6.Agent16Raw44B10LAClosed.complete B hB

/-- The accepted B1=0RB counter parent is the other literal top-level child. -/
theorem eq_0RB :
    child (some ⟨false,true,1⟩) = BB6.Agent16Raw44B10RBClosed.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0RB (B : Nat) (hB : 675 ≤ B) :
    Cover (WeightedBound B) (child (some ⟨false,true,1⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans
    (BB6.Agent16Raw44B10RBClosed.complete m (eq_0RB ▸ hm) k d hk hd)
    hB

/-- The B1=0RC parent is the exact third top-level child. -/
theorem eq_0RC :
    child (some ⟨false,true,2⟩) = BB6.Agent16Raw44B1RCJoin.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem cover_0RC (B : Nat) (hB : 7107 ≤ B) :
    Cover (WeightedBound B) (child (some ⟨false,true,2⟩)) := by
  rw [eq_0RC]
  exact BB6.Agent16Raw44B1RCJoin.cover_at B (by omega)

/-- The remaining top-level Raw44 obligations after consuming B1=0LA,
    B1=0RB and B1=0RC, together with the already accepted 0RD, 1RC and
    1LC children. -/
def pending : List Move :=
  ((BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩).erase
    ⟨false,true,1⟩).erase ⟨false,true,2⟩

theorem pending_count : pending.length = 9 := by decide +kernel
theorem pending_distinct : pending.Nodup := by decide +kernel

/-- A stronger top-level Raw44 parent interface: the complete B1=0LA,
    B1=0RB and B1=0RC subtrees are discharged alongside the accepted 0RD,
    1RC and 1LC children, leaving nine literal B1 child Covers. -/
theorem complete (B : Nat) (hB : 7107 ≤ B)
    (h : ∀ v ∈ pending, Cover (WeightedBound B) (child (some v))) :
    Cover (WeightedBound B) parent := by
  have hWithout0LA : ∀ v ∈
      BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩,
      Cover (WeightedBound B) (child (some v)) := by
    exact BB6.Agent16Raw44TopJoin.consume B
      (BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩)
      ⟨false,true,1⟩ (cover_0RB B (by omega)) h
  have hWithout0LA0RB : ∀ v ∈
      (BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩).erase ⟨false,true,1⟩,
      Cover (WeightedBound B) (child (some v)) := by
    exact BB6.Agent16Raw44TopJoin.consume B
      ((BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩).erase ⟨false,true,1⟩)
      ⟨false,true,2⟩ (cover_0RC B hB) h
  have hWithout0LA : ∀ v ∈ BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩,
      Cover (WeightedBound B) (child (some v)) := by
    exact BB6.Agent16Raw44TopJoin.consume B
      (BB6.Agent16Raw44TopJoinFurther.pending.erase ⟨false,false,0⟩)
      ⟨false,true,1⟩ (cover_0RB B (by omega)) hWithout0LA0RB
  have hAll : ∀ v ∈ BB6.Agent16Raw44TopJoinFurther.pending,
      Cover (WeightedBound B) (child (some v)) := by
    exact BB6.Agent16Raw44TopJoin.consume B
      BB6.Agent16Raw44TopJoinFurther.pending
      ⟨false,false,0⟩ (cover_0LA B hB) hWithout0LA
  exact BB6.Agent16Raw44TopJoinFurther.complete B (by omega) hAll

#print axioms complete
end BB6.Agent16Raw44TopJoinB10LA
