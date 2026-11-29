import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C0
def codes : List Nat := [21,6,22,8,11,15,16,23,1,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 12))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C1
def codes : List Nat := [21,6,22,8,11,15,16,23,2,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 14)),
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
.split (5,false) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.last (5,true) 41),
.leaf (.last (5,true) 43),
.leaf (.last (5,true) 41),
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
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 20),
.split (5,false) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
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
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 18),
.split (5,false) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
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
.leaf (.last (5,true) 49),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 0 28 false (4))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 4 15 false (4))),
.leaf (.basic (.side 14 2 true (-1))),
.leaf (.basic (.side 0 25 false (4))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.split (5,false) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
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
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 12 4 true (0))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 18),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C2
def codes : List Nat := [21,6,22,8,11,15,16,23,8,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C3
def codes : List Nat := [21,6,22,8,11,15,16,23,14,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 14)),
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
.split (5,false) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 15)),
.leaf (.last (5,true) 38),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 8 9 false (3))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 18 19 false (3))),
.leaf (.basic (.side 4 13 false (4))),
.leaf (.last (5,true) 93),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 11 21 false (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 18 31 true (-3))),
.leaf (.basic (.side 19 29 true (-3))),
.leaf (.basic (.side 21 21 false (3))),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 18),
.split (5,false) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 15)),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,1,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,10,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 27 true (-1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,4,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,4,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,8,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,8,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,1,128,128,256,8,1,1,4096,4096],[128,1,128,512,32,4096,128,1,128,512,32,4096,4096],6144⟩),
.leaf (.basic (.side 0 35 true (-1))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 16),
.split (5,false) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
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
.leaf (.far 6 true ⟨0,[0,1,2,3,4,5,2,2,4,4,2,2],[34359738368,65536,1073741824,256,64,16,34359738368,64,1073741824,1048576,262144,65536,268500992,104958328832,104958328832,4294967296,1073741824,268435456,65536,1073741824,34359803904,16384,4096,65536,103884587008,104975106048,104975106048,67108864,16777216,268435456,34359803904,16777216,104975106048,16384,4096,65536,68719476736],[16,65536,128,524288,2048,68719476736,65536,64,524288,1073741824,8388608,68719476736,268435456,1073807360,2147483648,105495207936,34359738368,68719476736,65536,1073741824,8192,65536,131072,68719476736,268435456,70078496768,33554432,105008668672,536870912,68719476736,65536,16777216,8192,104706670592,131072,68719476736,68719476736],101995180032⟩),
.leaf (.basic (.side 14 2 true (-1))),
.leaf (.far 6 true ⟨0,[0,1,2,3,4,5,2,2,4,4,2,2],[34359738368,65536,1073741824,256,64,1024,34359738368,64,1073741824,1048576,262144,4194304,268500992,104958328832,104958328832,4294967296,1073741824,17179869184,65536,1073741824,34359803904,16384,4096,65536,103884587008,104975106048,104975106048,67108864,16777216,268435456,34359803904,16777216,104975106048,16384,4096,65536,68719476736],[16,65536,128,524288,2048,68719476736,65536,64,524288,1073741824,8388608,68719476736,268435456,1073807360,2147483648,105495207936,34359738368,68719476736,65536,1073741824,8192,65536,131072,68719476736,268435456,70078496768,33554432,105008668672,536870912,68719476736,65536,16777216,8192,104706670592,131072,68719476736,68719476736],101995182080⟩),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.split (5,false) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,1,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 25 true (-1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,4,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,4,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,8,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,15,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,15,15,8,64],[15,1,15,8,32,64,64],64⟩),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 16 6 true (2))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C4
def codes : List Nat := [21,6,22,8,11,15,16,23,20,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C5
def codes : List Nat := [21,6,22,8,11,15,16,23,3,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C6
def codes : List Nat := [21,6,22,8,11,15,16,23,9,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 17 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C7
def codes : List Nat := [21,6,22,8,11,15,16,23,15,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C8
def codes : List Nat := [21,6,22,8,11,15,16,23,21,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 17 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C9
def codes : List Nat := [21,6,22,8,11,15,16,23,4,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 11 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C10
def codes : List Nat := [21,6,22,8,11,15,16,23,10,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C11
def codes : List Nat := [21,6,22,8,11,15,16,23,16,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 9 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C12
def codes : List Nat := [21,6,22,8,11,15,16,23,22,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C13
def codes : List Nat := [21,6,22,8,11,15,16,23,5,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C14
def codes : List Nat := [21,6,22,8,11,15,16,23,11,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C14
