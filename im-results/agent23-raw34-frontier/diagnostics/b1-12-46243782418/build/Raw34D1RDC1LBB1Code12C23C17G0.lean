import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 14))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.last (0,true) 27),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.last (0,true) 27),
.leaf (.basic (.side 8 46 false (3))),
.leaf (.basic (.side 21 6 true (-3))),
.leaf (.basic (.side 21 6 false (-1))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 21 12 false (-1))),
.leaf (.last (0,true) 70),
.leaf (.basic (.side 21 10 false (-1))),
.leaf (.basic (.side 16 12 false (1))),
.leaf (.basic (.side 21 11 false (-1))),
.leaf (.basic (.side 9 32 false (3))),
.leaf (.basic (.side 21 10 false (-1))),
.leaf (.basic (.side 21 8 false (-1))),
.leaf (.basic (.side 23 1 false (-3))),
.leaf (.basic (.side 21 4 true (-3))),
.leaf (.basic (.side 23 1 false (-3))),
.leaf (.last (0,true) 27),
.leaf (.basic (.side 22 2 false (-2))),
.leaf (.basic (.side 22 2 true (-3))),
.leaf (.basic (.side 22 2 false (-2))),
.leaf (.basic (.side 20 4 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 32),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 27),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 19)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 10 42 false (3))),
.leaf (.basic (.side 19 6 true (-3))),
.leaf (.basic (.side 19 6 false (-1))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 19 12 false (-1))),
.leaf (.last (0,true) 68),
.leaf (.basic (.side 19 10 false (-1))),
.leaf (.basic (.side 16 12 false (1))),
.leaf (.basic (.side 19 11 false (-1))),
.leaf (.basic (.side 9 30 false (3))),
.leaf (.basic (.side 19 10 false (-1))),
.leaf (.basic (.side 19 8 false (-1))),
.leaf (.basic (.side 21 1 false (-3))),
.leaf (.basic (.side 19 4 true (-3))),
.leaf (.basic (.side 21 1 false (-3))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 20 2 false (-2))),
.leaf (.basic (.side 20 2 true (-3))),
.leaf (.basic (.side 20 2 false (-2))),
.leaf (.basic (.side 18 4 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 48),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 8 8 true (0))),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 30),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 8 10 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 12 4 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 27)),
.leaf (.basic (.side 4 26 false (4))),
.leaf (.last (0,true) 31),
.leaf (.basic (.side 10 22 false (3))),
.leaf (.last (0,true) 31),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.last (0,true) 17),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.last (0,true) 32),
.leaf (.last (0,true) 31),
.leaf (.basic (.side 10 15 false (3))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 8 10 true (0))),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 10 8 true (0))),
.leaf (.last (0,true) 17),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 25)),
.leaf (.last (0,true) 51),
.leaf (.last (0,true) 36),
.leaf (.basic (.side 10 20 false (3))),
.leaf (.basic (.side 10 17 false (3))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.last (0,true) 25),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.last (0,true) 47),
.leaf (.last (0,true) 34),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.basic (.side 10 15 false (3))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 4 18 false (4))),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.last (0,true) 23),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 25)),
.leaf (.basic (.side 11 26 false (3))),
.leaf (.last (0,true) 36),
.leaf (.basic (.side 10 20 false (3))),
.leaf (.basic (.side 10 17 false (3))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,6,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.last (0,true) 47),
.leaf (.last (0,true) 34),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.basic (.side 10 15 false (3))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C17.C14
