import Raw30
import Raw30FrontierPrune
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30Consolidated
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent32Raw30FrontierPrune

-- Import the improved4 / 2028-entry Raw30 frontier, not the older root3
-- or improved3 modules with the same module name.
theorem old_frontier_count : BB6.Agent32Raw30.frontier.length = 2028 :=
  BB6.Agent32Raw30.frontier_count

def frontier : List Entry := prune BB6.Agent32Raw30.frontier accepted

theorem refinement (B : Nat) (hB : 2000 ≤ B)
    (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound B m) :
    ∀ m, compatible BB6.Agent32Raw30.parent m → WeightedBound B m :=
  refine_accepted BB6.Agent32Raw30.parent BB6.Agent32Raw30.frontier B hB
    (BB6.Agent32Raw30.parent_refinement B (by omega)) hrest

/-- Multiplicity of canonical fresh labels in the literal completion space. -/
def weight : Nat → List Move → Nat
  | _, [] => 1
  | c, mv::tail => (if mv.next.val = c then 6-c else 1) *
      weight (nextCut c mv) tail

def mass (F : List Entry) : Nat :=
  F.foldl (fun n e => n + weight 4 e.1 * 25^(8-e.1.length)) 0

theorem frontier_count : frontier.length = 1976 := by decide
theorem frontier_mass : mass frontier = 36005859375 := by decide

#print axioms refinement
#print axioms frontier_count
#print axioms frontier_mass
end BB6.Agent32Raw30Consolidated
