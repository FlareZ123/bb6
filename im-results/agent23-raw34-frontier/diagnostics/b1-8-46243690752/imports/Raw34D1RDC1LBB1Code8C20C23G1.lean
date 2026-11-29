import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C15
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,17]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,0],[128,256,8,520,4096,4096,2,4,8,520,4096,4096,4096],[1024,1,1024,512,4608,520,16,1,1024,8,520,8,4096],7216⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C16
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,23]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C17
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 10 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 6 true (0))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C18
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,12]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,8,64],[16,1,16,8,8,16,64],80⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.last (4,false) 17)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C19
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 15 6 true (0))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,64,64],[18,6,2,6,32,16,64],96⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C20
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,24]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C21
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,7]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 27),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 15),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C22
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,13]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C23
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,19]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 18 10 false (1))),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,8,64],[16,1,16,8,8,8,64],80⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 18 3 false (0))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C24
def codes : List Nat := [21,24,22,8,11,15,16,23,0,19,0,25]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.last (4,false) 16),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C20.C23.C24
