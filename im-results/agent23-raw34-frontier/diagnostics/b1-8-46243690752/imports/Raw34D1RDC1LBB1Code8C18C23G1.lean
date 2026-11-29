import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C15
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,17,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,4096,512,128,256,8,512,4096,512,4096],[16,1,16,512,512,4096,16,1,16,512,4096,4096,4096],5136⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C16
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,23,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C17
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 15 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.far 5 true ⟨0,[0,1,2,3,4,1,2,3,4,4],[2048,65536,64,256,64,16,67584,65600,64,1048576,262144,65536,67584,1073809408,1073809472,256,64,268435456,67584,64,1073809472,1048576,262144,65536,1879115776,1895893056,1895893056,67108864,16777216,268435456,1073741824],[67584,65536,128,524288,2048,1073741824,65536,65600,524288,64,8388608,1073741824,67584,65600,128,524288,2048,1073741824,65536,64,524288,1073809408,8388608,1073741824,1879115776,1359020096,33554432,1929971776,536870912,1073741824,1073741824],2134008320⟩),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 12 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 18 13 false (3))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 17)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C18
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,12,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C19
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,18,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 8 10 true (1))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.last (5,true) 19),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 15 19 true (0))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,16,64],[22,6,2,6,32,64,64],64⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 18),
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
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C20
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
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
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[16,1,16,8,8,8,64],112⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.last (4,false) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C21
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,7,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 42 1 false (2))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.basic (.side 9 42 true (1))),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 39 1 false (1))),
.leaf (.basic (.side 23 1 false (1))),
.leaf (.basic (.side 21 1 false (1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 17 1 false (-1))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C22
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,13,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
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
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C23
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,19,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 23 1 false (1))),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.basic (.side 14 4 true (1))),
.leaf (.basic (.side 18 13 true (0))),
.leaf (.basic (.side 26 1 false (2))),
.leaf (.basic (.side 19 1 false (1))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 31 1 false (1))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.basic (.side 27 1 false (1))),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 20 1 false (0))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 15 2 true (1))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C24
def codes : List Nat := [21,12,22,8,11,15,16,23,0,19,25,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 11 4 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 19 3 false (1))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code8.C18.C23.C24
