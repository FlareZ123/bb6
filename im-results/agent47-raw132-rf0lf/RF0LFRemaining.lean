import RF0LFPartial
import Raw132RF0LF0LARoot
import Raw132RF0LF0LBRoot
import Raw132RF0LF0LCRoot
import Raw132RF0LF0LDRoot
import Raw132RF0LF0LERoot
namespace BB6.Agent47RF0LFPartial
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
theorem joinRemaining
    (h1LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 2]) m → WeightedBound 1000 m)
    (h1LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 6]) m → WeightedBound 1000 m)
    (h1LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 10]) m → WeightedBound 1000 m)
    (h1LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 14]) m → WeightedBound 1000 m)
    (h1LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 18]) m → WeightedBound 1000 m) : Cover (WeightedBound 1000) parent :=
  join BB6.Agent20Raw132RF0LF0LA.cover BB6.Agent20Raw132RF0LF0LB.cover BB6.Agent20Raw132RF0LF0LC.cover BB6.Agent20Raw132RF0LF0LD.cover BB6.Agent20Raw132RF0LF0LE.cover h1LA h1LB h1LC h1LD h1LE
#print axioms joinRemaining
end BB6.Agent47RF0LFPartial
