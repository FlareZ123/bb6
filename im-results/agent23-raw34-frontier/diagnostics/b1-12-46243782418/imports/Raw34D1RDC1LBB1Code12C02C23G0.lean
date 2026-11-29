import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C0
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,1,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C1
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C2
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C3
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C4
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,1,64],[8,16,1,8,1,8,64],80⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 0 18 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C5
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,3,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C6
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,9,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 0 28 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 1 16 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C7
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,15,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 6 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C8
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,21,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 0 26 true (0))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 1 16 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C9
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,4,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C10
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,10,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C11
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,16,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C12
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,22,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C13
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,5,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 11 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C14
def codes : List Nat := [21,19,22,12,11,15,16,23,0,8,11,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C2.C23.C14
