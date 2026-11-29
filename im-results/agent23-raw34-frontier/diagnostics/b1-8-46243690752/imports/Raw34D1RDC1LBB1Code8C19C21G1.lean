import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C15
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,17]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.last (4,true) 44),
.leaf (.basic (.side 14 15 false (2))),
.leaf (.basic (.side 17 15 false (2))),
.leaf (.basic (.side 10 13 false (3))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,2,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 17 6 true (-1))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 14 16 false (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 19 true (-1))),
.leaf (.basic (.side 17 10 false (1))),
.leaf (.basic (.side 9 19 true (-1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,46,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.basic (.side 20 2 false (0))),
.leaf (.basic (.side 20 2 true (-1))),
.leaf (.basic (.side 20 2 false (0))),
.leaf (.basic (.side 14 12 false (2))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,46,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,46,64],[16,46,2,46,64,8,64],64⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C16
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,23]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (4,true) 40),
.leaf (.basic (.side 15 13 false (2))),
.leaf (.basic (.side 15 23 false (2))),
.leaf (.basic (.side 10 11 false (3))),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,2,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 15 6 true (-1))),
.leaf (.basic (.side 15 6 false (1))),
.leaf (.basic (.side 15 14 false (1))),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 9 17 true (-1))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 9 17 true (-1))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.basic (.side 18 2 true (-1))),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 9 17 true (-1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,34,64],64⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C17
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 32 false (5))),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 27),
.leaf (.basic (.side 8 8 true (0))),
.leaf (.last (5,false) 29),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 28),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 30),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C18
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,12]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 17 45 true (-3))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 19 15 true (0))),
.leaf (.basic (.side 14 6 true (1))),
.leaf (.basic (.side 16 6 false (1))),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.basic (.side 16 12 false (0))),
.leaf (.basic (.side 14 9 true (1))),
.leaf (.basic (.side 16 10 false (0))),
.leaf (.basic (.side 14 9 true (1))),
.leaf (.basic (.side 16 11 false (1))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 16 10 false (2))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 17),
.leaf (.last (4,true) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C19
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.last (5,false) 27),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 27),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 12 4 true (0))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.basic (.side 13 2 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C20
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,24]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C21
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,7]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.basic (.side 28 8 true (2))),
.leaf (.last (4,true) 30),
.leaf (.basic (.side 28 44 false (5))),
.leaf (.basic (.side 14 14 false (1))),
.leaf (.basic (.side 35 6 true (3))),
.leaf (.basic (.side 15 6 false (-1))),
.leaf (.basic (.side 1 50 false (6))),
.leaf (.basic (.side 15 12 false (0))),
.leaf (.basic (.side 9 25 true (-1))),
.leaf (.basic (.side 15 10 false (0))),
.leaf (.basic (.side 2 44 false (5))),
.leaf (.basic (.side 15 11 false (-1))),
.leaf (.basic (.side 66 50 false (1))),
.leaf (.basic (.side 15 10 false (0))),
.leaf (.basic (.side 15 8 false (0))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 15 2 true (-1))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 14 3 false (0))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C22
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,13]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.basic (.side 0 29 true (0))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 8 19 true (1))),
.leaf (.basic (.side 15 6 true (2))),
.leaf (.basic (.side 21 6 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 17 9 true (1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 15 9 true (1))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.basic (.side 9 20 true (1))),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.basic (.side 9 9 true (1))),
.leaf (.basic (.side 17 2 false (1))),
.leaf (.last (4,true) 15),
.leaf (.basic (.side 17 2 false (1))),
.leaf (.last (4,true) 15),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C23
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,19]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[32,32,32,4,32,32,64],[16,32,2,34,64,32,64],64⟩),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 28 12 false (1))),
.leaf (.basic (.side 16 6 true (-1))),
.leaf (.basic (.side 15 6 false (-1))),
.leaf (.far 1 true ⟨0,[0,0],[32,32,32,4,32,32,64],[16,32,2,34,64,32,64],64⟩),
.leaf (.basic (.side 35 12 false (-1))),
.leaf (.basic (.side 9 29 true (-2))),
.leaf (.basic (.side 31 10 false (-1))),
.leaf (.basic (.side 9 34 false (5))),
.leaf (.basic (.side 15 11 false (-1))),
.leaf (.far 1 true ⟨0,[0,0],[32,32,32,4,32,32,64],[16,32,2,34,64,32,64],64⟩),
.leaf (.basic (.side 9 14 false (3))),
.leaf (.basic (.side 27 8 false (-1))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C24
def codes : List Nat := [21,18,22,8,11,15,16,23,7,0,0,25]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 11 4 true (1))),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 15 6 true (2))),
.leaf (.basic (.side 20 6 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 7 8 true (1))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 9 6 true (1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.basic (.side 9 20 true (1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (1))),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C21.C24
