import Raw132E01LCD10LERoot
namespace BB6.Agent20Raw132E01LCD10LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,16,10,24,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132E01LCD10LE
