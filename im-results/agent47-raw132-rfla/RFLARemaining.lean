import RFLAPartial
import Raw132RFLA0LCRoot
import Raw132RFLA0LDRoot
import Raw132RFLA0LERoot
import Raw132RFLA0LFRoot
namespace BB6.Agent47RFLAPartial
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
theorem joinRemaining
    (h0LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 0, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 2, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 6, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 10, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 14, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 18, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 22, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1RF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 23, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) : Cover (WeightedBound 10000) parent :=
  join h0LA BB6.Agent20Raw132RFLA0LC.cover BB6.Agent20Raw132RFLA0LD.cover BB6.Agent20Raw132RFLA0LE.cover BB6.Agent20Raw132RFLA0LF.cover h1LA h1LB h1LC h1LD h1LE h1LF h1RF
#print axioms joinRemaining
end BB6.Agent47RFLAPartial
