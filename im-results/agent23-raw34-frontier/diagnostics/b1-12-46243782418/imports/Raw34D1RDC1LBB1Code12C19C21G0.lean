import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 39),
.leaf (.last (5,false) 32),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 8 8 true (0))),
.leaf (.last (5,false) 58),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 37),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 37),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 41),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 1 25 true (1))),
.leaf (.basic (.side 1 22 true (1))),
.leaf (.basic (.side 37 6 false (2))),
.leaf (.basic (.side 1 22 true (1))),
.leaf (.basic (.side 30 12 false (0))),
.leaf (.basic (.side 30 9 true (4))),
.leaf (.basic (.side 30 10 false (0))),
.leaf (.basic (.side 2 21 true (1))),
.leaf (.basic (.side 32 11 false (1))),
.leaf (.basic (.side 3 20 true (1))),
.leaf (.basic (.side 34 10 false (0))),
.leaf (.basic (.side 57 8 false (5))),
.leaf (.basic (.side 27 2 false (-1))),
.leaf (.basic (.side 21 2 true (4))),
.leaf (.basic (.side 27 2 false (-1))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 22 1 true (4))),
.leaf (.last (0,true) 24),
.leaf (.basic (.side 22 1 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 29),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 29),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 15),
.leaf (.basic (.side 13 2 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 23 31 false (4))),
.leaf (.basic (.side 1 22 true (1))),
.leaf (.basic (.side 15 8 true (2))),
.leaf (.basic (.side 1 22 true (1))),
.leaf (.basic (.side 41 12 false (1))),
.leaf (.basic (.side 30 9 true (4))),
.leaf (.basic (.side 9 14 true (1))),
.leaf (.basic (.side 2 21 true (1))),
.leaf (.basic (.side 9 16 true (1))),
.leaf (.basic (.side 3 20 true (1))),
.leaf (.basic (.side 9 17 true (1))),
.leaf (.basic (.side 9 15 true (1))),
.leaf (.basic (.side 27 2 false (-1))),
.leaf (.basic (.side 21 2 true (4))),
.leaf (.basic (.side 27 2 false (-1))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 22 1 true (4))),
.leaf (.last (0,true) 24),
.leaf (.basic (.side 22 1 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 18 13 true (0))),
.leaf (.basic (.side 19 13 true (0))),
.leaf (.last (0,true) 21),
.leaf (.basic (.side 8 10 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 0 35 true (0))),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 0 35 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 4 16 false (4))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,24,2,1,64],[64,16,16,8,16,16,64],64⟩),
.leaf (.last (0,true) 22),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,24,2,1,64],[64,16,16,8,16,16,64],64⟩),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 6 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 40 17 false (1))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 10 40 false (3))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (0,true) 34),
.leaf (.basic (.side 18 15 true (2))),
.leaf (.last (0,true) 27),
.leaf (.basic (.side 18 15 true (2))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.last (0,true) 32),
.leaf (.basic (.side 14 15 false (1))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 10 12 false (3))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (0,true) 34),
.leaf (.basic (.side 14 16 false (1))),
.leaf (.last (0,true) 27),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,7,18,0,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C21.C14
