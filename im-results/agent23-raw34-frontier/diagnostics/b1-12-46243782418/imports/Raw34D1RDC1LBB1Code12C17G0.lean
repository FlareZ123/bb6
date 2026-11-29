import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,1,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 12))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,2,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 13)),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.split (5,true) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 false (4))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.last (5,false) 46),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.last (5,false) 28),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 0 20 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 4 34 true (0))),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.last (5,false) 27),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.basic (.side 4 26 true (0))),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.split (5,false) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 29 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 27 false (4))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,12,8,64],[32,16,8,8,8,64,64],64⟩),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,12,8,64],[32,16,8,8,8,64,64],64⟩),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 152 61 false (5))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,12,8,64],[32,16,8,8,8,64,64],64⟩),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 15 9 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.split (5,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 13 2 true (0))),
.leaf (.last (5,false) 26),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 18 false (4))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 21 29 false (3))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.last (5,false) 26),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 4 14 false (4))),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.last (5,false) 23),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 16),
.split (5,false) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 13 2 true (1))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 4 15 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 23 false (4))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,12,8,64],[32,16,8,8,8,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,12,8,64],[32,16,8,8,8,64,64],64⟩),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 60 false (6))),
.leaf (.basic (.side 0 24 false (4))),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,8,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,14,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 13)),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.split (5,true) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 false (4))),
.leaf (.basic (.side 24 3 true (2))),
.leaf (.basic (.side 10 9 false (3))),
.leaf (.basic (.side 24 3 true (2))),
.leaf (.basic (.side 10 31 false (3))),
.leaf (.basic (.side 36 3 true (1))),
.leaf (.basic (.side 17 15 false (2))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 10 20 false (3))),
.leaf (.basic (.side 10 18 true (0))),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.last (5,false) 25),
.leaf (.basic (.side 10 19 false (3))),
.leaf (.basic (.side 10 18 true (0))),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.far 4 true ⟨0,[0,1,2,2,3,2,3,1],[4194304,12713984,12718144,256,64,16777216,4194304,64,12718144,16384,4096,16777216,12713984,12718144,29495360,16384,4096,16777216,29491200,29491200,29495360,256,64,16777216,16777216],[32,4194304,128,8192,16,16,131072,64,8192,12718144,65536,65536,8388608,12718144,8192,12726336,4194304,4194304,8388608,12713984,128,8192,4194304,4194304,16777216],29359918⟩),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.split (5,true) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 24 3 true (2))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 1 34 true (1))),
.leaf (.basic (.side 19 3 true (2))),
.leaf (.basic (.side 67 3 true (-2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 10 33 false (3))),
.leaf (.basic (.side 15 20 true (2))),
.leaf (.basic (.side 10 29 false (3))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.basic (.side 20 19 true (2))),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.basic (.side 10 25 false (3))),
.leaf (.basic (.side 43 3 true (-2))),
.leaf (.basic (.side 22 3 true (3))),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.basic (.side 20 3 true (1))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.split (5,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 13 2 true (0))),
.leaf (.last (5,false) 40),
.leaf (.basic (.side 32 3 true (1))),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 27),
.leaf (.basic (.side 10 15 false (3))),
.leaf (.last (5,false) 25),
.leaf (.basic (.side 10 13 false (3))),
.leaf (.basic (.side 10 19 false (3))),
.leaf (.basic (.side 10 16 true (0))),
.leaf (.basic (.side 9 13 false (3))),
.leaf (.last (5,false) 23),
.leaf (.basic (.side 10 10 false (3))),
.leaf (.basic (.side 10 11 false (3))),
.leaf (.last (5,false) 21),
.leaf (.far 4 true ⟨0,[0,1,2,3,2,1,2,3],[65536,8388608,64,256,64,16777216,65536,64,64,1048576,262144,16777216,25231360,25231360,16842816,256,64,16777216,8388608,64,16842816,1048576,262144,16777216,16777216],[2048,65536,128,524288,16,8388608,8388608,64,524288,64,65536,65552,2048,8454144,128,524288,65536,8388608,8388608,64,524288,8454144,65536,65536,16777216],32931362⟩),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.split (5,true) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 13 2 true (1))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 26 3 true (2))),
.leaf (.basic (.side 19 3 true (2))),
.leaf (.basic (.side 55 3 true (-2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 43 3 true (-2))),
.leaf (.basic (.side 15 20 true (2))),
.leaf (.basic (.side 10 13 false (3))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 10 15 false (3))),
.leaf (.basic (.side 3 30 true (1))),
.leaf (.basic (.side 10 25 false (3))),
.leaf (.basic (.side 10 21 false (3))),
.leaf (.basic (.side 41 3 true (-4))),
.leaf (.basic (.side 22 3 true (3))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,24,16,64,64],[32,16,16,8,16,16,64],96⟩),
.leaf (.basic (.side 23 3 true (-2))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,20,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,3,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,9,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,15,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,21,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,4,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,10,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,16,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,22,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,5,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,11,6,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C17.C14
