import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C15
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,17,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 14 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C16
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,23,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 12 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C17
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 0 152 false (7))),
.leaf (.basic (.side 10 30 true (1))),
.leaf (.basic (.side 10 17 false (5))),
.leaf (.basic (.side 15 7 true (2))),
.leaf (.basic (.side 21 5 false (2))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 32 13 false (3))),
.leaf (.basic (.side 31 5 false (2))),
.leaf (.basic (.side 23 5 false (2))),
.leaf (.basic (.side 47 5 false (2))),
.leaf (.basic (.side 21 17 false (4))),
.leaf (.basic (.side 41 5 false (2))),
.leaf (.basic (.side 23 19 false (4))),
.leaf (.basic (.side 10 19 true (2))),
.leaf (.basic (.side 10 19 true (1))),
.leaf (.basic (.side 10 17 true (2))),
.leaf (.basic (.side 23 2 false (-1))),
.leaf (.basic (.side 35 5 false (2))),
.leaf (.basic (.side 23 2 false (-1))),
.leaf (.basic (.side 19 2 true (2))),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C18
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,12,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 5 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C19
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,18,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 9 24 true (-1))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.far 2 true ⟨0,[0,1,0,1],[64,64,64,256,2048,1024,64,64,64,256,2048,1024,4096],[64,1024,128,128,64,4096,64,64,128,64,64,4096,4096],4096⟩),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 52 2 false (0))),
.leaf (.basic (.side 10 11 true (2))),
.leaf (.basic (.side 10 17 true (1))),
.leaf (.basic (.side 10 11 true (2))),
.leaf (.far 2 true ⟨0,[0,1,0,1],[196,196,196,256,2048,1024,196,196,196,256,2048,1024,4096],[4,1024,128,128,64,4096,4,196,128,196,64,4096,4096],4096⟩),
.leaf (.basic (.side 10 17 true (2))),
.leaf (.basic (.side 10 21 true (0))),
.leaf (.basic (.side 10 15 true (2))),
.leaf (.basic (.side 10 23 true (0))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 9 18 true (1))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 23 2 false (-1))),
.leaf (.basic (.side 10 13 true (2))),
.leaf (.basic (.side 23 2 false (-1))),
.leaf (.basic (.side 19 2 true (2))),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C20
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 0 25 false (5))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,16,1024,128,256,8,16,4096,1024,4096],[16,16,16,512,16,4096,16,16,16,512,16,4096,4096],7200⟩),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,512,1024,128,256,8,16,4096,1024,4096],[8,16,16,512,16,4096,512,16,16,512,512,4096,4096],7200⟩),
.leaf (.basic (.side 16 5 true (4))),
.leaf (.basic (.side 10 11 true (2))),
.leaf (.basic (.side 16 5 true (4))),
.leaf (.basic (.side 39 11 false (2))),
.leaf (.basic (.side 13 11 true (3))),
.leaf (.basic (.side 10 15 true (2))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 10 17 true (2))),
.leaf (.basic (.side 5 16 true (2))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 23 4 false (1))),
.leaf (.basic (.side 14 7 true (3))),
.leaf (.basic (.side 23 4 false (1))),
.leaf (.basic (.side 19 2 true (4))),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C21
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,7,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.basic (.side 26 1 false (0))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 34 9 false (2))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 30 29 false (2))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 31 13 false (3))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 35 15 false (3))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 10 17 true (2))),
.leaf (.basic (.side 10 15 true (2))),
.leaf (.last (0,true) 21),
.leaf (.basic (.side 30 1 false (0))),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 23),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C22
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,13,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 10 15 true (2))),
.leaf (.basic (.side 6 14 true (2))),
.leaf (.last (0,true) 23),
.leaf (.basic (.side 17 3 true (4))),
.leaf (.last (0,true) 23),
.leaf (.last (0,true) 23),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C23
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,19,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (0,true) 20),
.leaf (.last (0,true) 20),
.leaf (.last (0,true) 20),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 26 1 false (0))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 10 13 true (2))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,32,64],[64,38,2,38,1,4,64],64⟩),
.leaf (.basic (.side 7 13 true (2))),
.leaf (.basic (.side 10 17 true (1))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 10 19 true (1))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.last (0,true) 21),
.leaf (.basic (.side 11 9 true (2))),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C24
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,25,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 16 4 true (4))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 13 8 true (3))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.last (0,true) 21),
.leaf (.basic (.side 17 3 true (4))),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 23),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5])),
.leaf (.basic (.closed 18 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C24
