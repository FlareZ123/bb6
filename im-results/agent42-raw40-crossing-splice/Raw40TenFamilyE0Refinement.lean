import Raw40TenFamilyRefinement
import Raw40E0Seven

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent42Raw40TenFamilyE0Refinement
open BB6Coverage BB6.Agent47CanonicalFrontier

/-- Remove seven exact A0LE/A1LE E0 cylinders from the ten-family
    Raw40 frontier, preserving every other canonical residual. -/
def remaining : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0Seven.prune BB6.Agent42Raw40TenFamilyRefinement.remaining

/-- The seven independently proved E0 cylinders refine the ten-family
    frontier to 67 explicit residual Cover obligations. -/
theorem count : remaining.length = 67 := by decide

/-- The exact seven-child E0 Cover splice preserves the ten-family
    weighted bound and leaves only the 67 listed five-hole cylinders. -/
theorem sound :
    ∀ m, TNFQuotientCompatible BB6.Agent19Raw40.parent m →
      WeightedBound 75493794 m ∨
        ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  intro m hm
  exact BB6.Agent19Raw40.E0Seven.prune_sound 75493794 (by decide)
    BB6.Agent42Raw40TenFamilyRefinement.remaining m
    (BB6.Agent42Raw40TenFamilyRefinement.sound m hm)

#print axioms count
#print axioms sound
end BB6.Agent42Raw40TenFamilyE0Refinement
