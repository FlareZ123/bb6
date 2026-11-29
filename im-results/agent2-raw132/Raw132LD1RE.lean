import Raw132LD1RERoot
namespace BB6.Agent20Raw132LD1RE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
/-- Exact E0=1LD/E1=1RE child; reconstructed by prepare_ld_sibling.sh. -/
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,19,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132LD1RE
