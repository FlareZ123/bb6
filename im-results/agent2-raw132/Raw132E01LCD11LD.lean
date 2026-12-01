import Raw132E01LCD11LDRoot
namespace BB6.Agent20Raw132E01LCD11LD
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,14,10,24,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132E01LCD11LD
