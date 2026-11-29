import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent10ZipAudit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot

/-- At cut six, the fully closed audit needs only the exact first-hole query
    and the already checked child audits. No residual-list reduction is needed. -/
theorem zipCheck_split {B p n s kids}
    (hq : zipQueryOK B p n s = true)
    (hk : ∀ mv, zipCheck B (refine p s (some mv)) (kids mv) = true) :
    zipCheck B p (.split n s kids) = true := by
  simp only [zipCheck, Bool.and_eq_true]
  exact ⟨hq, allMoves_of _ hk⟩

/-- The original soundness theorem at the six-state cut is sufficient. -/
theorem cover_of_zipCheck {B p t}
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hn : weightedTNFNoAssignedHalt p)
    (hc : zipCheck B p t = true) : Cover (WeightedBound B) p :=
  (certifiedZip B p t hr hn hc).toCover

#print axioms zipCheck_split
#print axioms cover_of_zipCheck
end BB6.Agent10ZipAudit
