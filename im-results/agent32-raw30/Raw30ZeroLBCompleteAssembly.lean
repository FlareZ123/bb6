import Raw30ZeroLBFourAssembly
import Raw30ZeroLARoot
import Raw30OneLARoot
import Raw30ZeroLERoot
import Raw30OneLERoot

namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

/-- Complete weighted-2000 Cover of the Raw30/0LB cylinder, conditional only
    on source-accepted Covers for the four residual children 0LA, 1LA, 0LE,
    and 1LE. The 1RD, 0RE and 1RE children are already consumed by the
    imported four-child assembly. -/
theorem cover (m : Machine) (hm : compatible parent m) : WeightedBound 2000 m :=
  cover_of_remaining_four
    BB6.Agent32Raw30ZeroLA.cover
    BB6.Agent32Raw30OneLA.cover
    BB6.Agent32Raw30ZeroLE.cover
    BB6.Agent32Raw30OneLE.cover
    m hm

#print axioms cover
end BB6.Agent32Raw30ZeroLB
