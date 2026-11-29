import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C15
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,17]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,0],[128,256,8,520,4096,4096,2,4,8,520,4096,4096,4096],[4608,16,64,512,64,520,520,16,64,8,1,8,4096],7216⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C16
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,23]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C17
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 16 false (4))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 10 12 false (4))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 16 13 true (1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 10 18 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C18
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,12]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C19
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 27),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 25),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 16 11 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,64,64],[32,6,2,6,22,16,64],96⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 21 7 false (2))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 21 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C20
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,24]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C21
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,7]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 16 false (4))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 20),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C22
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,13]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (4,false) 18),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C23
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,19]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.far 6 false ⟨0,[0,1,2,1,3,3,4,5,4,4,2,1],[128,256,8,512,68719476736,256,128,256,32768,69005017152,68719476736,2147483776,524288,1048576,2097152,2097152,68719476736,256,2147483648,4294967296,134217728,8590196800,68719476736,73014444032,33554432,67108864,134217728,69139234880,68719476736,70967624064,128,256,32768,262208,68719476736,2147483776,68719476736],[262208,16,262208,512,64,262208,262208,65536,262208,512,64,262208,65536,4194304,262208,2097152,262144,65536,262208,268435456,1073741824,8589934592,1073741824,262208,69005017152,268435456,16777216,134217728,16777216,69005017152,262208,65536,16777216,512,64,262208,68719476736],86970017308⟩),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.basic (.side 18 3 false (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,8,64],[8,16,1,8,1,8,64],80⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C24
def codes : List Nat := [21,19,22,12,11,15,16,23,0,20,0,25]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 11 5 true (3))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C4.C23.C24
