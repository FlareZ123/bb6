import Raw44TopJoinB10RA
import Raw44B10LBClosedAssembled
import Canonical68StableBatch

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent16Raw44TopJoinB10LB

open BB6Coverage

abbrev parent : PartialMachine := BB6.Agent16Raw44Top.parent
abbrev child (t : Transition) : PartialMachine := BB6.Agent16Raw44Top.child t

/-- Exact equality between the B1=0LB top-level child and the generated
six-hole B1=0LB root. -/
theorem eq_0LB :
    child (some ⟨false,false,1⟩) =
      BB6.Agent16Raw44B10LBClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

/-- The generated B1=0LB Cover is lifted at its actual certified bound.
Do not use the obsolete 6,766,859 reduction floor: leaf 682 alone
requires 17,234,061. The exact champion consumer can use the already
proved lower bound 2^63. -/
theorem bound_le_pow63 :
    BB6.Agent16Raw44B10LBClosed.bound ≤ 2^63 := by
  decide

theorem cover_0LB (B : Nat) (hLB : BB6.Agent16Raw44B10LBClosed.bound ≤ B) :
    Cover (WeightedBound B) (child (some ⟨false,false,1⟩)) := by
  rw [eq_0LB]
  exact BB6.Agent31StableParentBatch.liftCover
    hLB BB6.Agent16Raw44B10LBClosed.cover

/-- Seven top-level Raw44 child obligations remain after consuming both
B1=0RA and B1=0LB. -/
def pending : List Move :=
  BB6.Agent16Raw44TopJoinB10RA.pending.erase ⟨false,false,1⟩

theorem pending_count : pending.length = 7 := by decide +kernel

theorem pending_distinct : pending.Nodup := by decide +kernel

/-- The Raw44 seven-hole parent Cover, conditional on seven remaining
children. Both B1=0RA and B1=0LB are discharged by their exact six-hole
frontiers. -/
theorem complete (B : Nat) (hB : 7107 ≤ B)
    (hLB : BB6.Agent16Raw44B10LBClosed.bound ≤ B)
    (hPending7 : ∀ v ∈ pending,
      Cover (WeightedBound B) (child (some v))) :
    Cover (WeightedBound B) parent := by
  apply BB6.Agent16Raw44TopJoinB10LA.complete B (by omega)
  intro v hv
  by_cases h0RA : v = ⟨false,true,0⟩
  · subst v
    exact BB6.Agent16Raw44TopJoinB10RA.cover_0RA B (by omega)
  · by_cases h0LB : v = ⟨false,false,1⟩
    · subst v
      exact cover_0LB B hLB
    · have hvRA : v ∈ BB6.Agent16Raw44TopJoinB10RA.pending :=
        List.mem_erase.mpr ⟨h0RA,hv⟩
      have hv' : v ∈ pending := List.mem_erase.mpr ⟨h0LB,hvRA⟩
      exact hPending7 v hv'

#eval BB6.Agent16Raw44B10LBClosed.bound
#print axioms bound_le_pow63
#print axioms cover_0LB
#print axioms complete

end BB6.Agent16Raw44TopJoinB10LB
