import Raw132LDParent
import Raw132LD1LA
import Raw132LD1LB
import Raw132LDLC
import Raw132LD0LE
import Raw132LD1LE
import Raw132LD1RE
import Raw132LD0LF
import Raw132LD0RF
import Raw132LD1LF
import Raw132LD1RF

/-! Final assembly target. Requires all ten original-source child builds,
    including their generated imports; no unconditional acceptance is asserted
    until this root has passed its own kernel/axiom audit. -/
namespace BB6.Agent2Raw132LDComplete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

theorem all_children : BB6.Agent2Raw132LDParent.E1Covers 100000 :=
  ⟨BB6.Agent20Raw132LD1LA.exact_cover,
   BB6.Agent20Raw132LD1LB.exact_cover,
   BB6.Agent20Raw132LDLC.exact_cover,
   BB6.Agent20Raw132LD0LE.exact_cover,
   BB6.Agent20Raw132LD1LE.exact_cover,
   BB6.Agent20Raw132LD1RE.exact_cover,
   BB6.Agent20Raw132LD0LF.exact_cover,
   BB6.Agent20Raw132LD0RF.exact_cover,
   BB6.Agent20Raw132LD1LF.exact_cover,
   BB6.Agent20Raw132LD1RF.exact_cover⟩

theorem cover : Cover (WeightedBound 100000) BB6.Agent2Raw132LDParent.p :=
  BB6.Agent2Raw132LDParent.cover_from_literal 100000 (by decide) all_children

#print axioms all_children
#print axioms cover
end BB6.Agent2Raw132LDComplete
