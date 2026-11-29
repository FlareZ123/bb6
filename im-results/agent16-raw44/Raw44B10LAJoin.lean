import Raw44B10LAC1Easy
import Raw44B10LAC10RCGrowth
import Raw44B10LAC10LAClosedAssembled
import Raw44B10LAC10LBClosedAssembled
import Raw44B10LAC11LBClosedAssembled
import Raw44B10LAC11RDClosedAssembled
import WeightedTNF
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10LAJoin
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent16Raw44B10LAC1Easy (parent slot child parent_root parent_hole halt_bound)

theorem support : TNFSupport parent 4 := by
  intro s t h
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  · have ht : parent (0, false) = some (some ⟨true,true,1⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (0, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (1, false) = some (some ⟨true,true,2⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (1, true) = some (some ⟨false,false,0⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (2, false) = some (some ⟨false,true,3⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (2, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (3, false) = some (some ⟨true,false,3⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (3, true) = some (some ⟨true,false,1⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (4, false) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (4, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (5, false) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (5, true) = none := by decide +kernel
    rw [ht] at h
    cases h

private theorem liftBound (a B : Nat) (m : Machine) (h : a ≤ B) (hb : WeightedBound a m) : WeightedBound B m :=
  fun k d hk hd => Nat.le_trans (hb k d hk hd) h

theorem eq_0LA : child (some ⟨false,false,0⟩) = BB6.Agent16Raw44B10LAC10LAClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem eq_0LB : child (some ⟨false,false,1⟩) = BB6.Agent16Raw44B10LAC10LBClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem eq_1LB : child (some ⟨true,false,1⟩) = BB6.Agent16Raw44B10LAC11LBClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem eq_1RD : child (some ⟨true,true,3⟩) = BB6.Agent16Raw44B10LAC11RDClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem eq_0RC : child (some ⟨false,true,2⟩) = BB6.Agent16Raw44B10LAC10RC.table := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

/-- Only ten representative C1 children remain as hypotheses. F destinations are
    discharged by the kernel-checked fresh-state permutation theorem. -/
theorem complete (B : Nat) (hB : 135 ≤ B)
    (h0RA : Cover (WeightedBound B) (child (some ⟨false,true,0⟩)))
    (h0RD : Cover (WeightedBound B) (child (some ⟨false,true,3⟩)))
    (h1LA : Cover (WeightedBound B) (child (some ⟨true,false,0⟩)))
    (h1RA : Cover (WeightedBound B) (child (some ⟨true,true,0⟩)))
    (h1RB : Cover (WeightedBound B) (child (some ⟨true,true,1⟩)))
    (h1RC : Cover (WeightedBound B) (child (some ⟨true,true,2⟩)))
    (h0LE : Cover (WeightedBound B) (child (some ⟨false,false,4⟩)))
    (h0RE : Cover (WeightedBound B) (child (some ⟨false,true,4⟩)))
    (h1LE : Cover (WeightedBound B) (child (some ⟨true,false,4⟩)))
    (h1RE : Cover (WeightedBound B) (child (some ⟨true,true,4⟩)))
    : Cover (WeightedBound B) parent := by
  apply Cover.leaf parent
  apply tnf_branch_sound B 4 parent slot (by decide) support parent_hole (by decide) parent_root
  · intro m hm
    exact liftBound 15 B m (by omega) (halt_bound m hm)
  · intro v hv m hm
    rcases v with ⟨w,r,q⟩
    change q.val < 4 at hv
    have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
    rcases hq with rfl|rfl|rfl|rfl <;> cases w <;> cases r
    · exact liftBound 70 B m (by omega) (BB6.Agent16Raw44B10LAC10LAClosed.complete m (eq_0LA ▸ hm))
    · exact h0RA.sound m hm
    · exact h1LA.sound m hm
    · exact h1RA.sound m hm
    · exact liftBound 86 B m (by omega) (BB6.Agent16Raw44B10LAC10LBClosed.complete m (eq_0LB ▸ hm))
    · exact (BB6.Agent16Raw44B10LAC1Easy.cover_0RB B).sound m hm
    · exact liftBound 135 B m (by omega) (BB6.Agent16Raw44B10LAC11LBClosed.complete m (eq_1LB ▸ hm))
    · exact h1RB.sound m hm
    · exact (BB6.Agent16Raw44B10LAC1Easy.cover_0LC B).sound m hm
    · exact (BB6.Agent16Raw44B10LAC10RC.cover B).sound m (eq_0RC ▸ hm)
    · exact (BB6.Agent16Raw44B10LAC1Easy.cover_1LC B).sound m hm
    · exact h1RC.sound m hm
    · exact (BB6.Agent16Raw44B10LAC1Easy.cover_0LD B).sound m hm
    · exact h0RD.sound m hm
    · exact (BB6.Agent16Raw44B10LAC1Easy.cover_1LD B).sound m hm
    · exact liftBound 87 B m (by omega) (BB6.Agent16Raw44B10LAC11RDClosed.complete m (eq_1RD ▸ hm))
  · intro q hq w r m hm
    have he : q=4 := by omega
    subst q
    cases w <;> cases r
    · exact h0LE.sound m hm
    · exact h0RE.sound m hm
    · exact h1LE.sound m hm
    · exact h1RE.sound m hm

#print axioms complete
end BB6.Agent16Raw44B10LAJoin
