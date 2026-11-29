import Raw139NormalizedCertified19Finite

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent14Raw139NormalizedCertified20Finite

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedE0CutsFinite
open BB6.Agent14Raw139NormalizedE0OneRFConditional
open BB6.Agent14Raw139NormalizedCertified19Finite

/-- The twenty exact normalized Raw139 cylinders whose whole-parent Covers
    are independently source-accepted.  This list reuses the already audited
    prospective twenty-row cut; ZeroLF is now supplied by the original-source
    parent theorem in Raw139E0ZeroLF56AfterSource.lean. -/
def sourceAcceptedTwenty : List PartialMachine := prospectiveTwenty

theorem sourceAcceptedTwenty_count :
    sourceAcceptedTwenty.length = 20 := by
  decide

theorem sourceAcceptedTwenty_each_once :
    ∀ q ∈ sourceAcceptedTwenty,
      (remainingTables.filter (fun p => sameTable p q)).length = 1 := by
  decide

def normalizedAfterSourceAcceptedTwenty : List PartialMachine :=
  remainingTables.filter
    (fun p => !(matchesAny p sourceAcceptedTwenty))

theorem normalizedAfterSourceAcceptedTwenty_count :
    normalizedAfterSourceAcceptedTwenty.length = 47 := by
  decide

/-- Exact generic reinsertion for the twenty source-accepted parent Covers. -/
theorem remainingTables_cover_from_47_certified (B : Nat)
    (h20 : ∀ q ∈ sourceAcceptedTwenty,
      Cover (WeightedBound B) q)
    (h47 : ∀ p ∈ normalizedAfterSourceAcceptedTwenty,
      Cover (WeightedBound B) p) :
    ∀ p ∈ remainingTables, Cover (WeightedBound B) p :=
  remainingTables_cover_from_filter B sourceAcceptedTwenty h20
    (by simpa [normalizedAfterSourceAcceptedTwenty] using h47)

#print axioms sourceAcceptedTwenty_count
#print axioms sourceAcceptedTwenty_each_once
#print axioms normalizedAfterSourceAcceptedTwenty_count
#print axioms remainingTables_cover_from_47_certified

end BB6.Agent14Raw139NormalizedCertified20Finite
