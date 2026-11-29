import Raw30ZeroLBFiveAssembly
import Raw30OneRERoot

namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

/-- Consume the source-accepted OneRE Cover as well as 1RD and 0RE.
    Only the four literal children 0LA, 1LA, 0LE and 1LE remain. -/
theorem cover_of_remaining_four
    (h0 : ∀ m, compatible (FAR.fromCodes [7,24,11,0,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h2 : ∀ m, compatible (FAR.fromCodes [7,24,11,2,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h16 : ∀ m, compatible (FAR.fromCodes [7,24,11,16,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h18 : ∀ m, compatible (FAR.fromCodes [7,24,11,18,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (m : Machine) (hm : compatible parent m) : WeightedBound 2000 m :=
  cover_of_remaining_five h0 h2 h16 h18 BB6.Agent32Raw30OneRE.cover m hm

#print axioms cover_of_remaining_four
end BB6.Agent32Raw30ZeroLB
