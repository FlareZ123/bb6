import Raw132RFLBRoot
namespace BB6.Agent20Raw132RFLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
theorem exact_cover : Cover (WeightedBound 10000) (FAR.fromCodes [7,24,11,24,13,24,17,24,21,24,6,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132RFLB
