import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,1,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,2,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,8,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,14,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 3 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,20,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,3,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,9,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,15,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,21,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,4,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,10,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,16,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,22,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,5,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,11,12,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C18.C14
