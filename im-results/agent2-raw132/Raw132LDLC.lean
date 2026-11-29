import Raw132LDLCRoot
namespace BB6.Agent20Raw132LDLC
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
/-- Exact six-hole E0=1LD/E1=1LC child. Generated source is audited by prepare_ldlc.sh. -/
theorem exact_cover : Cover (WeightedBound 100000) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,10,24,24]) :=
  Cover.leaf _ cover
#print axioms exact_cover
end BB6.Agent20Raw132LDLC
