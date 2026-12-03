import Raw132LCParent
import Raw132E01LCD11LA
import Raw132E01LCD11LB
import Raw132E01LCD11LD
import Raw132E01LCD10LE
import Raw132E01LCD11LE
import Raw132E01LCD11RE
import Raw132E01LCD10LF
import Raw132E01LCD10RF
import Raw132E01LCD11LF
import Raw132E01LCD11RF

namespace BB6.Agent46Raw132LCComplete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

theorem all_children : BB6.Agent46Raw132LCParent.D1Covers 100000 :=
  ⟨BB6.Agent20Raw132E01LCD11LA.exact_cover,
   BB6.Agent20Raw132E01LCD11LB.exact_cover,
   BB6.Agent20Raw132E01LCD11LD.exact_cover,
   BB6.Agent20Raw132E01LCD10LE.exact_cover,
   BB6.Agent20Raw132E01LCD11LE.exact_cover,
   BB6.Agent20Raw132E01LCD11RE.exact_cover,
   BB6.Agent20Raw132E01LCD10LF.exact_cover,
   BB6.Agent20Raw132E01LCD10RF.exact_cover,
   BB6.Agent20Raw132E01LCD11LF.exact_cover,
   BB6.Agent20Raw132E01LCD11RF.exact_cover⟩

theorem cover : Cover (WeightedBound 100000) BB6.Agent2Raw132E0LCParent.p :=
  BB6.Agent46Raw132LCParent.cover_from_literal 100000 (by decide) all_children

#print axioms all_children
#print axioms cover
end BB6.Agent46Raw132LCComplete
