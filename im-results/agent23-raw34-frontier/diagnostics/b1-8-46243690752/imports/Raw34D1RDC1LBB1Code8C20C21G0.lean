import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C0
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C1
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C2
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C3
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C4
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C5
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C6
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C7
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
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
.leaf (.last (5,false) 20),
.leaf (.basic (.side 18 1 true (4))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 18 1 true (4))),
.leaf (.basic (.side 13 6 true (2))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 8 12 true (2))),
.leaf (.last (5,false) 19)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C8
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C9
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C10
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C11
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 10 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C12
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C13
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 11 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C14
def codes : List Nat := [21,24,22,8,11,15,16,23,0,7,0,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 3 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C21.C14
