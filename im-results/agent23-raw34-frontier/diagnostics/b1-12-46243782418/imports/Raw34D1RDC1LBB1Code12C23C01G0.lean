import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C0
def codes : List Nat := [21,1,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C1
def codes : List Nat := [21,2,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 50 false (6)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C2
def codes : List Nat := [21,8,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 19 3 true (3))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 15 9 true (2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 2 20 true (1))),
.leaf (.basic (.side 8 26 true (1))),
.leaf (.basic (.side 4 18 true (1))),
.leaf (.basic (.side 2 20 true (1))),
.leaf (.basic (.side 8 22 true (1))),
.leaf (.basic (.side 8 25 true (1))),
.leaf (.basic (.side 10 27 true (1))),
.leaf (.basic (.side 6 16 true (1))),
.leaf (.basic (.side 36 13 false (3))),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.basic (.side 10 23 true (1))),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 17 5 true (2))),
.leaf (.basic (.side 0 24 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C3
def codes : List Nat := [21,14,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.basic (.side 8 16 false (3))),
.leaf (.basic (.side 0 40 true (-2))),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 23 31 true (1))),
.leaf (.basic (.side 16 9 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,1,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 8 26 false (3))),
.leaf (.basic (.side 8 22 false (3))),
.leaf (.basic (.side 8 24 false (3))),
.leaf (.basic (.side 8 20 false (3))),
.leaf (.basic (.side 16 17 false (1))),
.leaf (.basic (.side 8 24 false (3))),
.leaf (.basic (.side 16 17 false (1))),
.leaf (.basic (.side 8 22 false (3))),
.leaf (.basic (.side 16 13 false (1))),
.leaf (.basic (.side 8 18 false (3))),
.leaf (.basic (.side 16 13 false (1))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 18 5 false (0))),
.leaf (.last (5,true) 23),
.leaf (.basic (.side 18 5 false (0))),
.leaf (.last (5,true) 23)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C4
def codes : List Nat := [21,20,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 19 3 true (3))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 15 9 true (2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 2 20 true (1))),
.leaf (.basic (.side 8 26 true (1))),
.leaf (.basic (.side 4 18 true (1))),
.leaf (.basic (.side 2 20 true (1))),
.leaf (.basic (.side 9 14 true (1))),
.leaf (.basic (.side 8 25 true (1))),
.leaf (.basic (.side 10 19 true (1))),
.leaf (.basic (.side 6 16 true (1))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 17 5 true (2))),
.leaf (.basic (.side 0 24 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C5
def codes : List Nat := [21,3,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 8 19 true (0))),
.leaf (.basic (.side 8 25 true (0))),
.leaf (.basic (.side 10 10 true (0))),
.leaf (.basic (.side 0 26 true (0))),
.leaf (.basic (.side 16 13 true (0))),
.leaf (.basic (.side 23 13 true (0))),
.leaf (.basic (.side 8 32 false (3))),
.leaf (.basic (.side 17 13 true (0))),
.leaf (.basic (.side 28 29 true (-2))),
.leaf (.basic (.side 26 13 true (1))),
.leaf (.basic (.side 26 27 true (-2))),
.leaf (.basic (.side 8 17 true (0))),
.leaf (.basic (.side 6 57 false (5))),
.leaf (.basic (.side 16 13 true (1))),
.leaf (.basic (.side 216 48 false (0))),
.leaf (.basic (.side 24 25 true (-2))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.basic (.side 21 13 true (0))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 18 13 true (0))),
.leaf (.basic (.side 19 13 true (0))),
.leaf (.basic (.side 8 28 false (3))),
.leaf (.basic (.side 16 13 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C6
def codes : List Nat := [21,9,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 12 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C7
def codes : List Nat := [21,15,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 12 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C8
def codes : List Nat := [21,21,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 6 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C9
def codes : List Nat := [21,4,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 18 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C10
def codes : List Nat := [21,10,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 15 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C11
def codes : List Nat := [21,16,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 16 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C12
def codes : List Nat := [21,22,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 15 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C13
def codes : List Nat := [21,5,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 17 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C14
def codes : List Nat := [21,11,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C14
