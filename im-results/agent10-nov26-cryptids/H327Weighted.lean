import FirstHolePath
import Nov26Pair8

namespace BB6.Agent10Nov26.H327

open BB6.Agent10Nov26
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem leaf_eq_forget (m : Machine) : leaf m = forgetHaltRows m := rfl

/-- H327's exact ten-step first-hole schedule in the Raw9 one-hole leaf. -/
def first_hole_path : List (Nat × Slot) :=
  [(1, (1, false)), (2, (2, false)), (4, (1, true)), (5, (3, false)),
   (6, (4, true)), (7, (0, true)), (8, (3, true)), (9, (4, false)),
   (10, (5, false)), (13, (2, true))]

theorem first_hole_reachable : FirstHolePath (leaf n2) 6 := by
  rw [leaf_eq_forget]
  exact checked_from_root n2 first_hole_path (by decide +kernel)

/-- Every completion of H327's single remaining halt slot is covered
    by the weighted TNF certificate, for every score bound. -/
def weighted_certificate (B : Nat) :
    WeightedTNFCertificate B (leaf n2) 6 := by
  rw [leaf_eq_forget]
  exact forgetHaltRows_nonhaltCertificate B n2 (by rfl) n2_never

theorem weighted_cover (B : Nat) :
    Cover (WeightedBound B) (leaf n2) :=
  (weighted_certificate B).toCover

#print axioms first_hole_reachable
#print axioms weighted_cover

end BB6.Agent10Nov26.H327
