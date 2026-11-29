import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C0
def codes : List Nat := [21,1,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 11))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C1
def codes : List Nat := [21,2,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C2
def codes : List Nat := [21,8,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C3
def codes : List Nat := [21,14,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C4
def codes : List Nat := [21,20,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C5
def codes : List Nat := [21,3,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C6
def codes : List Nat := [21,9,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C7
def codes : List Nat := [21,15,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C8
def codes : List Nat := [21,21,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C9
def codes : List Nat := [21,4,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C10
def codes : List Nat := [21,10,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C11
def codes : List Nat := [21,16,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C12
def codes : List Nat := [21,22,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C13
def codes : List Nat := [21,5,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C14
def codes : List Nat := [21,11,22,8,11,15,16,23,0,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 0 [0,1,2,3]))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C14
