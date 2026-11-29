import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,21,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,45,71,72,73,74,75],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 4 14 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 10 13 true (2))),
.leaf (.basic (.side 6 12 true (2))),
.split (5,true) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 20)),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 17 1 true (5))),
.split (5,true) [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70],
.leaf (.basic (.halt 20)),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
.leaf (.last (0,true) 21),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 1 18 true (1))),
.leaf (.basic (.side 1 18 true (1))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 1 18 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,4,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,4096,512,128,256,8,512,4096,512,4096],[4096,16,512,512,512,4096,4096,16,512,512,4096,4096,4096],5136⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,10,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 7 6 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,16,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,4096,512,128,256,8,512,4096,512,4096],[4096,16,512,512,512,4096,4096,16,512,512,4096,4096,4096],5136⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,22,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 4 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,5,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,11,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C14
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C15
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,17,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C16
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,23,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C18
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,12,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 11 2 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C21
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,7,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,28,54,80,106,132,133,134,135,136,137,138,139,140,141,142,143,144,170,171,197,198,199,200],
.leaf (.basic (.halt 13)),
.split (0,true) [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 44 false (6))),
.leaf (.basic (.side 22 13 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 8 8 true (0))),
.leaf (.last (4,false) 57),
.leaf (.basic (.side 27 26 true (1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 15 26 true (0))),
.leaf (.basic (.side 25 1 false (-1))),
.leaf (.basic (.side 50 1 false (2))),
.leaf (.basic (.side 23 1 false (-1))),
.leaf (.basic (.side 9 53 true (0))),
.leaf (.basic (.side 24 1 false (-2))),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 23 1 false (-1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.basic (.side 0 52 false (6))),
.split (4,false) [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53],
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
.leaf (.basic (.side 8 41 true (1))),
.leaf (.basic (.side 4 18 true (1))),
.leaf (.basic (.side 2 20 true (1))),
.leaf (.basic (.side 52 1 false (2))),
.leaf (.basic (.side 8 27 true (1))),
.leaf (.basic (.side 57 1 false (3))),
.leaf (.basic (.side 6 16 true (1))),
.leaf (.basic (.side 39 1 false (1))),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.basic (.side 49 1 false (3))),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 0 26 true (0))),
.leaf (.basic (.side 17 5 true (2))),
.leaf (.basic (.side 0 24 true (0))),
.split (0,true) [55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79],
.leaf (.basic (.halt 14)),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 20 1 false (0))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.basic (.side 24 1 false (-2))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.last (4,false) 28),
.leaf (.basic (.side 20 1 false (0))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 16 1 false (0))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 24),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.basic (.side 13 2 true (0))),
.split (4,false) [81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105],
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
.leaf (.basic (.side 8 41 true (1))),
.leaf (.basic (.side 4 18 true (1))),
.leaf (.basic (.side 2 20 true (1))),
.leaf (.basic (.side 9 14 true (1))),
.leaf (.basic (.side 8 27 true (1))),
.leaf (.basic (.side 10 19 true (1))),
.leaf (.basic (.side 6 16 true (1))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.last (0,true) 25),
.leaf (.basic (.side 21 1 true (5))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 0 26 true (0))),
.leaf (.basic (.side 17 5 true (2))),
.leaf (.basic (.side 0 24 true (0))),
.split (4,false) [107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 31 13 true (1))),
.leaf (.basic (.side 9 102 true (-1))),
.leaf (.basic (.side 10 10 true (0))),
.leaf (.basic (.side 0 26 true (0))),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 15 11 true (0))),
.leaf (.basic (.side 16 1 false (0))),
.leaf (.basic (.side 8 6 true (1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 35 1 false (1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 9 22 true (1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 20 1 false (0))),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.basic (.side 15 1 false (-1))),
.split (4,false) [145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.last (0,true) 15),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.last (0,true) 15),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 15 1 false (-1))),
.split (4,false) [172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196],
.leaf (.basic (.halt 14)),
.leaf (.last (0,true) 15),
.leaf (.last (0,true) 15),
.leaf (.last (0,true) 15),
.leaf (.last (0,true) 15),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 12 [5])),
.leaf (.basic (.closed 12 [5])),
.leaf (.basic (.closed 12 [5])),
.leaf (.basic (.closed 12 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C21
