import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C15
def codes : List Nat := [21,17,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C16
def codes : List Nat := [21,23,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C16
