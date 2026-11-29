import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C0
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,1,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 12))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C1
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,70,96,122,123,124,125],
.leaf (.basic (.halt 14)),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.split (4,false) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.last (4,true) 41),
.leaf (.last (4,true) 43),
.leaf (.last (4,true) 41),
.leaf (.basic (.side 0 30 false (4))),
.leaf (.basic (.side 0 30 false (4))),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 1 15 false (4))),
.leaf (.basic (.side 4 25 false (4))),
.leaf (.basic (.side 4 25 false (4))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 0 29 false (4))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.basic (.side 0 19 false (4))),
.split (4,false) [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 4 26 true (0))),
.leaf (.basic (.side 0 24 true (0))),
.leaf (.basic (.side 0 28 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 30 false (4))),
.leaf (.basic (.side 4 51 true (0))),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.basic (.side 4 25 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 4 34 true (0))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.basic (.side 0 19 false (4))),
.split (4,false) [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 24 false (4))),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 0 22 false (4))),
.leaf (.basic (.side 13 3 false (1))),
.leaf (.basic (.side 0 28 false (4))),
.leaf (.basic (.side 4 15 true (-1))),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 4 15 true (-1))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 0 22 false (4))),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 0 20 false (4))),
.leaf (.last (4,true) 49),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 0 28 false (4))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 4 15 false (4))),
.leaf (.basic (.side 14 2 true (-1))),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.last (4,true) 17),
.split (4,false) [97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 0 26 false (4))),
.leaf (.basic (.side 4 16 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 0 30 false (5))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.basic (.side 0 22 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 0 28 false (4))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 12 4 true (0))),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C2
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C3
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,70,96,122,123,124,125],
.leaf (.basic (.halt 14)),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.split (4,false) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 15)),
.leaf (.last (4,true) 38),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 8 9 false (3))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 18 19 false (3))),
.leaf (.basic (.side 4 13 false (4))),
.leaf (.last (4,true) 93),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 11 21 false (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 18 31 true (-3))),
.leaf (.basic (.side 19 29 true (-3))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 21 21 false (3))),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.split (4,false) [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69],
.leaf (.basic (.halt 15)),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,1,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,10,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 27 true (-1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,4,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,4,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,8,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,8,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,128,1,128,256,8,1,4096,1,4096],[128,1,128,512,4096,16,128,1,128,512,4096,16,4096],5120⟩),
.leaf (.basic (.side 0 35 true (-1))),
.split (4,false) [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 13 3 false (1))),
.leaf (.basic (.side 71 23 true (-3))),
.leaf (.basic (.side 0 21 true (-1))),
.leaf (.basic (.side 18 27 true (-3))),
.leaf (.basic (.side 0 21 true (-1))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.far 6 true ⟨0,[0,1,2,3,4,5,2,2,4,4,2,2],[17179869184,131072,1073741824,256,32,64,17179869184,64,1073741824,1048576,131072,262144,537001984,87778525184,87778525184,4294967296,536870912,1073741824,131072,1073741824,17180000256,16384,131072,4096,86704783360,87795302400,87795302400,67108864,536870912,16777216,17180000256,16777216,87795302400,16384,131072,4096,68719476736],[32,131072,128,524288,68719476736,1024,131072,64,524288,1073741824,68719476736,4194304,536870912,1073872896,2147483648,88583839744,68719476736,17179869184,131072,1073741824,8192,131072,68719476736,65536,536870912,70346997760,33554432,87828865024,68719476736,268435456,131072,16777216,8192,87258431488,68719476736,65536,68719476736],119179177984⟩),
.leaf (.basic (.side 14 2 true (-1))),
.leaf (.far 6 true ⟨0,[0,1,2,3,4,5,2,2,4,4,2,2],[17179869184,131072,1073741824,256,2048,64,17179869184,64,1073741824,1048576,8388608,262144,537001984,87778525184,87778525184,4294967296,34359738368,1073741824,131072,1073741824,17180000256,16384,131072,4096,86704783360,87795302400,87795302400,67108864,536870912,16777216,17180000256,16777216,87795302400,16384,131072,4096,68719476736],[32,131072,128,524288,68719476736,1024,131072,64,524288,1073741824,68719476736,4194304,536870912,1073872896,2147483648,88583839744,68719476736,17179869184,131072,1073741824,8192,131072,68719476736,65536,536870912,70346997760,33554432,87828865024,68719476736,268435456,131072,16777216,8192,87258431488,68719476736,65536,68719476736],119179179008⟩),
.leaf (.last (4,true) 17),
.split (4,false) [97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121],
.leaf (.basic (.halt 15)),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,1,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 25 true (-1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,4,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,4,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,8,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,8,15,64],[15,1,15,8,64,16,64],64⟩),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 6 true (2))),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C4
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C5
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,3,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C6
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,9,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 17 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C7
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,15,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C8
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,21,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 17 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C9
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,4,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 11 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C10
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,10,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C11
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,16,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 9 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C12
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,22,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C13
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,5,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C14
def codes : List Nat := [21,7,22,8,11,15,16,23,0,0,11,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C14
