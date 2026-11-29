import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C0
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,1,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C1
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 44 3 false (2))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 9 44 true (1))),
.leaf (.basic (.side 22 3 false (0))),
.leaf (.basic (.side 37 3 false (1))),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.basic (.side 17 3 false (0))),
.leaf (.basic (.side 23 3 false (2))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 4 15 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 19 3 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C2
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C3
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 19 15 true (0))),
.leaf (.basic (.side 30 3 false (2))),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 9 30 true (0))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 9 26 true (1))),
.leaf (.basic (.side 22 3 false (0))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.basic (.side 17 3 false (0))),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 18),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 10 8 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 19 3 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C4
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 14 23 false (5))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 16 5 false (2))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 27 11 false (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 15 23 false (5))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C5
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,3,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C6
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,9,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C7
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,15,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 10 4 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C8
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,21,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C9
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,4,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 19 7 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C10
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,10,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 19 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C11
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,16,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 19 7 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C12
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,22,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 17 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C13
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,5,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 23 9 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C14
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,11,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C14
