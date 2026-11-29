import Raw30ZeroLBAssembly
import Raw30OneRDRoot
import Raw30ZeroRERoot

namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

/-- The source-accepted 1RD and 0RE child Covers are consumed here, leaving
    only the five literal residual children 0LA, 1LA, 0LE, 1LE and 1RE. -/
theorem cover_of_remaining_five
    (h0 : ∀ m, compatible (FAR.fromCodes [7,24,11,0,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h2 : ∀ m, compatible (FAR.fromCodes [7,24,11,2,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h16 : ∀ m, compatible (FAR.fromCodes [7,24,11,16,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h18 : ∀ m, compatible (FAR.fromCodes [7,24,11,18,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h19 : ∀ m, compatible (FAR.fromCodes [7,24,11,19,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (m : Machine) (hm : compatible parent m) : WeightedBound 2000 m :=
  cover_of_children h0 h2 BB6.Agent32Raw30OneRD.cover h16
    BB6.Agent32Raw30ZeroRE.cover h18 h19 m hm

#print axioms cover_of_remaining_five
end BB6.Agent32Raw30ZeroLB
