import Raw132RFLDRoot
namespace BB6.Agent20Raw132RFLD
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
theorem exact_cover : Cover (WeightedBound 20000) (FAR.fromCodes [7,24,11,24,13,24,17,24,21,24,14,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132RFLD
