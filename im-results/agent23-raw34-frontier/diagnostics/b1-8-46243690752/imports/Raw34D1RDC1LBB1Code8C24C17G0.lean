import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C0
def codes : List Nat := [21,25,22,8,11,15,16,23,0,1,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C1
def codes : List Nat := [21,25,22,8,11,15,16,23,0,2,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C2
def codes : List Nat := [21,25,22,8,11,15,16,23,0,8,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C3
def codes : List Nat := [21,25,22,8,11,15,16,23,0,14,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C4
def codes : List Nat := [21,25,22,8,11,15,16,23,0,20,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C5
def codes : List Nat := [21,25,22,8,11,15,16,23,0,3,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C6
def codes : List Nat := [21,25,22,8,11,15,16,23,0,9,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C7
def codes : List Nat := [21,25,22,8,11,15,16,23,0,15,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 18)),
.leaf (.basic (.side 17 2 true (3))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 11 8 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 18 true (1))),
.leaf (.basic (.side 16 3 true (2))),
.leaf (.basic (.side 1 18 true (1))),
.leaf (.basic (.side 14 6 true (2))),
.leaf (.basic (.side 2 17 true (2))),
.leaf (.basic (.side 7 12 true (2))),
.leaf (.basic (.side 2 17 true (2))),
.leaf (.basic (.side 5 14 true (2))),
.leaf (.basic (.side 3 16 true (2))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 13 6 true (2))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 8 12 true (2))),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 18 1 true (4))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 18 1 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C8
def codes : List Nat := [21,25,22,8,11,15,16,23,0,21,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C9
def codes : List Nat := [21,25,22,8,11,15,16,23,0,4,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C10
def codes : List Nat := [21,25,22,8,11,15,16,23,0,10,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C11
def codes : List Nat := [21,25,22,8,11,15,16,23,0,16,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 10 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C12
def codes : List Nat := [21,25,22,8,11,15,16,23,0,22,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C13
def codes : List Nat := [21,25,22,8,11,15,16,23,0,5,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 11 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C14
def codes : List Nat := [21,25,22,8,11,15,16,23,0,11,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 3 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C17.C14
