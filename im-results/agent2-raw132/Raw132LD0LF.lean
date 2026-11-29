import Raw132LD0LFRoot
namespace BB6.Agent20Raw132LD0LF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
/-- Exact E0=1LD/E1=0LF child; reconstructed by prepare_ld_sibling.sh. -/
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,20,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132LD0LF
