import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent46CanonicalCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- A composable certificate for a fully closed quotient cut. The three
    obligations are the original checker, empty residual list and zero mass. -/
structure ClosedCut (B : Nat) (p : PartialMachine) (cut holes : Nat) (t : Cut) : Prop where
  checked : check B p cut t = true
  empty : residuals p cut t = []
  mass_zero : openMass holes cut t = 0

/-- A small decidable cut can be used as a leaf of a larger proof DAG. -/
theorem ClosedCut.of_checks {B p cut holes t}
    (hc : check B p cut t = true)
    (hn : (residuals p cut t).length = 0)
    (hm : openMass holes cut t = 0) : ClosedCut B p cut holes t :=
  ⟨hc, List.length_eq_zero_iff.mp hn, hm⟩

private theorem fold_zero (xs : List Move) (f : Move → Nat)
    (h : ∀ mv ∈ xs, f mv = 0) : xs.foldl (fun acc mv => acc + f mv) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons mv xs ih =>
    rw [List.foldl_cons, h mv (by simp), Nat.add_zero]
    apply ih
    intro x hx
    exact h x (by simp [hx])

/-- The exact checker equations compose without re-running the reduction
    of a checked child. Only the first-hole query at this node is new. -/
theorem ClosedCut.split {B p cut holes n s kids}
    (hq : zipQueryOK B p n s = true)
    (hk : ∀ mv, mv.next.val ≤ cut →
      ClosedCut B (refine p s (some mv)) (nextCut cut mv) (holes-1) (kids mv)) :
    ClosedCut B p cut holes (.split n s kids) := by
  constructor
  · simp only [check, Bool.and_eq_true]
    refine ⟨hq, allMoves_of _ ?_⟩
    intro mv
    by_cases h : mv.next.val ≤ cut
    · simp [h, (hk mv h).checked]
    · simp [h]
  · simp only [residuals]
    apply List.flatMap_eq_nil_iff.mpr
    intro mv hm
    have hle : mv.next.val ≤ cut := of_decide_eq_true (List.mem_filter.mp hm).2
    rw [(hk mv hle).empty]
    rfl
  · simp only [openMass]
    apply fold_zero
    intro mv hm
    have hle : mv.next.val ≤ cut := of_decide_eq_true (List.mem_filter.mp hm).2
    rw [(hk mv hle).mass_zero, Nat.mul_zero]

#print axioms ClosedCut.of_checks
#print axioms ClosedCut.split
end BB6.Agent46CanonicalCut
