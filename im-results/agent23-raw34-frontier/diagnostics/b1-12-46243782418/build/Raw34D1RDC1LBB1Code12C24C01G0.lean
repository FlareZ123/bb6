import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C0
def codes : List Nat := [21,1,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C1
def codes : List Nat := [21,2,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C2
def codes : List Nat := [21,8,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C3
def codes : List Nat := [21,14,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 14 3 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 27 11 false (2))),
.leaf (.basic (.side 3 14 true (2))),
.leaf (.basic (.side 27 11 false (2))),
.leaf (.basic (.side 6 11 true (2))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 16 1 true (4))),
.leaf (.last (5,false) 39),
.leaf (.basic (.side 16 1 true (4))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 17)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C4
def codes : List Nat := [21,20,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C5
def codes : List Nat := [21,3,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C6
def codes : List Nat := [21,9,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C7
def codes : List Nat := [21,15,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 18)),
.leaf (.basic (.side 13 6 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 8 12 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (4,false) 20),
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
.leaf (.basic (.side 17 2 true (3))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 11 8 true (2))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 18 1 true (4))),
.leaf (.basic (.side 14 7 true (2))),
.leaf (.basic (.side 18 1 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C8
def codes : List Nat := [21,21,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C9
def codes : List Nat := [21,4,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C10
def codes : List Nat := [21,10,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C11
def codes : List Nat := [21,16,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 10 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C12
def codes : List Nat := [21,22,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C13
def codes : List Nat := [21,5,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 11 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C14
def codes : List Nat := [21,11,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 3 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C14
