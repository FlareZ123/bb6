import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C15
def codes : List Nat := [21,17,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 16 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C16
def codes : List Nat := [21,23,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 14 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C17
def codes : List Nat := [21,6,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.last (5,true) 44),
.leaf (.basic (.side 16 8 true (-3))),
.leaf (.last (5,true) 36),
.leaf (.basic (.side 8 17 false (3))),
.leaf (.basic (.side 17 14 false (0))),
.leaf (.basic (.side 8 38 false (3))),
.leaf (.basic (.side 14 13 false (0))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 14 19 false (0))),
.leaf (.last (5,true) 70),
.leaf (.basic (.side 14 17 false (0))),
.leaf (.basic (.side 8 27 false (3))),
.leaf (.basic (.side 14 18 false (0))),
.leaf (.basic (.side 14 18 false (0))),
.leaf (.basic (.side 14 17 false (0))),
.leaf (.basic (.side 14 15 false (0))),
.leaf (.basic (.side 23 1 false (-3))),
.leaf (.basic (.side 14 12 true (-3))),
.leaf (.basic (.side 23 1 false (-3))),
.leaf (.last (5,true) 27),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 15 9 false (0))),
.leaf (.basic (.side 21 3 false (-1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C18
def codes : List Nat := [21,12,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.basic (.side 0 28 true (0))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 8 17 true (1))),
.leaf (.basic (.side 1 27 true (1))),
.leaf (.basic (.side 15 13 false (2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 8 14 true (1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 8 12 true (1))),
.leaf (.basic (.side 15 18 false (1))),
.leaf (.basic (.side 8 15 true (1))),
.leaf (.far 1 true ⟨0,[0,0],[7,7,7,4,8,1,64],[5,5,2,7,32,64,64],64⟩),
.leaf (.basic (.side 9 9 true (1))),
.leaf (.basic (.side 25 1 false (-1))),
.leaf (.basic (.side 8 10 true (1))),
.leaf (.basic (.side 25 1 false (-1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 66 false (6))),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 15 9 false (1))),
.leaf (.last (5,true) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C19
def codes : List Nat := [21,18,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 22 2 true (-3))),
.leaf (.basic (.side 19 6 false (0))),
.leaf (.basic (.side 13 11 false (1))),
.leaf (.basic (.side 17 12 false (0))),
.leaf (.basic (.side 38 31 true (0))),
.leaf (.basic (.side 14 13 false (0))),
.leaf (.basic (.side 20 37 true (-3))),
.leaf (.basic (.side 14 18 false (0))),
.leaf (.basic (.side 14 14 false (0))),
.leaf (.basic (.side 14 16 false (0))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 14 18 false (0))),
.leaf (.basic (.side 14 16 false (0))),
.leaf (.basic (.side 18 12 false (0))),
.leaf (.basic (.side 14 14 false (0))),
.leaf (.basic (.side 23 1 false (-3))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 23 1 false (-3))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 15 9 false (0))),
.leaf (.last (5,true) 24)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C20
def codes : List Nat := [21,24,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 13 2 true (1))),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 8 19 true (1))),
.leaf (.basic (.side 1 27 true (1))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 15 14 false (1))),
.leaf (.basic (.side 7 8 true (1))),
.leaf (.basic (.side 15 14 false (1))),
.leaf (.basic (.side 9 6 true (1))),
.leaf (.basic (.side 17 16 false (1))),
.leaf (.basic (.side 8 15 true (1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 11 4 true (1))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C21
def codes : List Nat := [21,7,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 32 false (5))),
.leaf (.basic (.side 23 17 true (-1))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 8 8 true (0))),
.leaf (.last (4,false) 47),
.leaf (.basic (.side 8 17 true (0))),
.leaf (.basic (.side 17 31 false (1))),
.leaf (.basic (.side 8 17 true (0))),
.leaf (.basic (.side 12 36 false (2))),
.leaf (.basic (.side 22 36 false (6))),
.leaf (.basic (.side 12 34 false (2))),
.leaf (.basic (.side 0 30 false (5))),
.leaf (.basic (.side 12 35 false (2))),
.leaf (.basic (.side 56 35 false (2))),
.leaf (.basic (.side 12 34 false (2))),
.leaf (.basic (.side 12 32 false (2))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.basic (.side 8 19 true (0))),
.leaf (.basic (.side 12 56 false (2))),
.leaf (.basic (.side 0 18 false (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C22
def codes : List Nat := [21,13,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 8 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C23
def codes : List Nat := [21,19,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 13 2 true (0))),
.leaf (.basic (.side 20 8 false (1))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 19 8 false (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 24 8 false (1))),
.leaf (.basic (.side 20 8 false (1))),
.leaf (.basic (.side 22 8 false (1))),
.leaf (.basic (.side 18 8 false (1))),
.leaf (.basic (.side 24 8 false (-1))),
.leaf (.basic (.side 22 8 false (1))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 20 8 false (1))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 4 14 false (4))),
.leaf (.basic (.side 16 8 false (3))),
.leaf (.basic (.side 15 8 false (0))),
.leaf (.basic (.side 12 4 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C24
def codes : List Nat := [21,25,22,12,11,15,16,23,0,19,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C1.C24
