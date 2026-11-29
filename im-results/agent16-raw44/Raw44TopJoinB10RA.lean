import Raw44TopJoinB10LA
import Raw44B10RAClosedAssembled
import Canonical68StableBatch

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent16Raw44TopJoinB10RA

open BB6Coverage

abbrev parent : PartialMachine := BB6.Agent16Raw44Top.parent
abbrev child (t : Transition) : PartialMachine := BB6.Agent16Raw44Top.child t

/-- Exact equality between the B1=0RA top-level child and the generated
six-hole B1=0RA root used by the frontier search. -/
theorem eq_0RA :
    child (some ⟨false,true,0⟩) =
      BB6.Agent16Raw44B10RAClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

/-- The generated B1=0RA frontier is much cheaper than the Raw44 parent
threshold, so it can be lifted and consumed as one of the nine top-level
children. -/
theorem bound_le_parent :
    BB6.Agent16Raw44B10RAClosed.bound ≤ 7107 := by
  decide

theorem cover_0RA (B : Nat) (hB : 7107 ≤ B) :
    Cover (WeightedBound B) (child (some ⟨false,true,0⟩)) := by
  rw [eq_0RA]
  exact BB6.Agent31StableParentBatch.liftCover
    (Nat.le_trans bound_le_parent hB)
    BB6.Agent16Raw44B10RAClosed.cover

/-- Eight top-level Raw44 child obligations remain after consuming B1=0RA. -/
def pending : List Move :=
  BB6.Agent16Raw44TopJoinB10LA.pending.erase ⟨false,true,0⟩

theorem pending_count : pending.length = 8 := by decide +kernel

theorem pending_distinct : pending.Nodup := by decide +kernel

/-- The Raw44 seven-hole parent Cover, conditional on the eight other
top-level children. B1=0RA is discharged by the exact six-hole frontier. -/
theorem complete (B : Nat) (hB : 7107 ≤ B)
    (h : ∀ v ∈ pending,
      Cover (WeightedBound B) (child (some v))) :
    Cover (WeightedBound B) parent := by
  apply BB6.Agent16Raw44TopJoinB10LA.complete B hB
  intro v hv
  by_cases h0 : v = ⟨false,true,0⟩
  · subst v
    exact cover_0RA B hB
  · have hv' : v ∈ pending := List.mem_erase.mpr ⟨h0,hv⟩
    exact h v hv'

#eval BB6.Agent16Raw44B10RAClosed.bound
#print axioms bound_le_parent
#print axioms cover_0RA
#print axioms complete

end BB6.Agent16Raw44TopJoinB10RA
