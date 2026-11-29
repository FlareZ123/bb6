import Raw132LD0LERoot
namespace BB6.Agent20Raw132LD0LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
/-- Exact E0=1LD/E1=0LE child; reconstructed by prepare_ld_sibling.sh. -/
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,16,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132LD0LE
