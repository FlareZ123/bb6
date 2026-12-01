import Raw132E01LCD10RFRoot
namespace BB6.Agent20Raw132E01LCD10RF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
/-- Exact E0=1LC, D1=0RF child; the packed source checker generates its proof. -/
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,21,10,24,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132E01LCD10RF
