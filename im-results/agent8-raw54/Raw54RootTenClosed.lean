import Raw54RootEightClosed
import Raw54OneRDGraft
import Raw54LBChoiceRootClosed
import Raw54RBChoiceBranch_Closed

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent8Raw54
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent47PartialAudit
open BB6Coverage.Agent10ZipAudit
open BB6.Agent8Raw54.OneRDGraft

/-- Consume the source-certified E1=0LB and E1=1RB child Covers together
    with the eight already closed root children. Only the ten members of
    rootRemaining10 remain conditional. The common bound is at least 2,000,000,
    matching the 0LB residual ledger; the 1RB child is lifted from 100,000. -/
theorem root_eight_complete_of_ten_at
    (B : Nat) (hB : 2000000 ≤ B)
    (hRemaining : ∀ mv, mv ∈ rootRemaining10 →
       ∀ m, compatible (rootChild mv) m → WeightedBound B m) :
    ∀ m, compatible raw54 m → WeightedBound B m := by
  have h0LB : Cover (WeightedBound 2000000) (rootChild ⟨false,false,1⟩) :=
    transportCover (p := rootChild ⟨false,false,1⟩)
      (q := BB6.Agent8Raw54.LBChoiceRootClosed.p)
      (Nat.le_refl 2000000) (by decide +kernel)
      BB6.Agent8Raw54.LBChoiceRootClosed.cover
  have h1RB : Cover (WeightedBound 100000) (rootChild ⟨true,true,1⟩) :=
    transportCover (p := rootChild ⟨true,true,1⟩)
      (q := BB6.Agent8Raw54.RBChoiceBranches.Raw54RBChoiceBranch_.p)
      (Nat.le_refl 100000) (by decide +kernel)
      BB6.Agent8Raw54.RBChoiceBranches.Raw54RBChoiceBranch_Closed.cover
  exact root_cover_of_eight_and_remaining10_at B hB
    e1_complete
    (lift39447 E1RA.complete_cover (by decide))
    (lift39447 E1RB.complete_cover (by decide))
    (lift39447 E1RC.complete_cover (by decide))
    (lift39447 E1RE.complete_cover (by decide))
    (lift39447 E1RF.complete_cover (by decide))
    (lift39447 E1OneRC.complete_cover (by decide))
    (lift39447 E1OneRE.complete_cover (by decide))
    h0LB h1RB hRemaining

#print axioms root_eight_complete_of_ten_at
end BB6.Agent8Raw54
