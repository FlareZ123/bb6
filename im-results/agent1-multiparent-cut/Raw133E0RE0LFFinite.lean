import PackedAction122
import Run0LastHole

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Generated.Raw133E0RE0LFFinite
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent29PackedRun BB6.Agent13BlankDelay

/-- Literal 1RB0LD1RC0RB0RD0RA1LE1LB0RE0LF1LA---. Only F1 is unassigned. -/
def sourceTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none

private def m0 : Motif := ⟨1,4,true,[false],[],[true,false,true,false],[false,true,false,true]⟩
private theorem m0_ok : (m0).Valid sourceTable := by
  refine ⟨by decide,by decide,?_⟩
  intro L R
  rfl

private def m1 : Motif := ⟨4,4,false,[true],[],[false,true,false,true],[true,false,true,false]⟩
private theorem m1_ok : (m1).Valid sourceTable := by
  refine ⟨by decide,by decide,?_⟩
  intro L R
  rfl

private def m2 : Motif := ⟨1,4,true,[true],[],[false,true,false,true],[true,false,true,false]⟩
private theorem m2_ok : (m2).Valid sourceTable := by
  refine ⟨by decide,by decide,?_⟩
  intro L R
  rfl

private theorem join_eq {n k t : Nat} {a b c : PZ}
    (h : prun sourceTable n a = some b) (g : prun sourceTable k b = some c)
    (ht : n+k=t) : prun sourceTable t a = some c := by
  subst t
  exact pjoin h g

private def c0 : PZ := ⟨0,0,0⟩
private def c1 : PZ := ⟨1,582309204,0⟩
private def acts0 : List (Action sourceTable) := [.prim 64, .sweep m0 m0_ok 2, .prim 4, .sweep m1 m1_ok 2, .prim 4, .sweep m0 m0_ok 3, .prim 4, .sweep m1 m1_ok 3, .prim 5, .sweep m2 m2_ok 3, .prim 28, .sweep m0 m0_ok 2, .prim 4, .sweep m1 m1_ok 2, .prim 4, .sweep m0 m0_ok 3, .prim 4, .sweep m1 m1_ok 3, .prim 4, .sweep m0 m0_ok 4, .prim 4, .sweep m1 m1_ok 4, .prim 4, .sweep m0 m0_ok 5]
private theorem checked0 : runActions acts0 c0 = some c1 := by decide +kernel
private theorem cost0 : actionsCost acts0 = 277 := rfl
private theorem seg0 : prun sourceTable 277 c0 = some c1 := by
  simpa only [cost0] using runActions_sound acts0 c0 c1 checked0
private theorem reach1 : prun sourceTable 277 c0 = some c1 := seg0

private def c2 : PZ := ⟨4,196136839853,1365⟩
private def acts1 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 5, .prim 4, .sweep m0 m0_ok 6, .prim 4, .sweep m1 m1_ok 6, .prim 4, .sweep m0 m0_ok 7, .prim 4, .sweep m1 m1_ok 7, .prim 4, .sweep m0 m0_ok 8, .prim 4, .sweep m1 m1_ok 8, .prim 20, .sweep m0 m0_ok 8, .prim 27, .sweep m0 m0_ok 2, .prim 4, .sweep m1 m1_ok 2, .prim 4, .sweep m0 m0_ok 3, .prim 4, .sweep m1 m1_ok 3]
private theorem checked1 : runActions acts1 c1 = some c2 := by decide +kernel
private theorem cost1 : actionsCost acts1 = 347 := rfl
private theorem seg1 : prun sourceTable 347 c1 = some c2 := by
  simpa only [cost1] using runActions_sound acts1 c1 c2 checked1
private theorem reach2 : prun sourceTable 624 c0 = some c2 := join_eq reach1 seg1 (by decide)

private def c3 : PZ := ⟨4,47884973,22906492245⟩
private def acts2 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 4, .prim 4, .sweep m1 m1_ok 4, .prim 4, .sweep m0 m0_ok 5, .prim 4, .sweep m1 m1_ok 5, .prim 4, .sweep m0 m0_ok 6, .prim 4, .sweep m1 m1_ok 6, .prim 4, .sweep m0 m0_ok 7, .prim 4, .sweep m1 m1_ok 7, .prim 4, .sweep m0 m0_ok 8, .prim 4, .sweep m1 m1_ok 8, .prim 4, .sweep m0 m0_ok 9, .prim 4, .sweep m1 m1_ok 9]
private theorem checked2 : runActions acts2 c2 = some c3 := by decide +kernel
private theorem cost2 : actionsCost acts2 = 360 := rfl
private theorem seg2 : prun sourceTable 360 c2 = some c3 := by
  simpa only [cost2] using runActions_sound acts2 c2 c3 checked2
private theorem reach3 : prun sourceTable 984 c0 = some c3 := join_eq reach2 seg2 (by decide)

private def c4 : PZ := ⟨4,11693,384307168202282325⟩
private def acts3 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 10, .prim 4, .sweep m1 m1_ok 10, .prim 4, .sweep m0 m0_ok 11, .prim 4, .sweep m1 m1_ok 11, .prim 4, .sweep m0 m0_ok 12, .prim 4, .sweep m1 m1_ok 12, .prim 4, .sweep m0 m0_ok 13, .prim 4, .sweep m1 m1_ok 13, .prim 4, .sweep m0 m0_ok 14, .prim 4, .sweep m1 m1_ok 14, .prim 4, .sweep m0 m0_ok 15, .prim 4, .sweep m1 m1_ok 15]
private theorem checked3 : runActions acts3 c3 = some c4 := by decide +kernel
private theorem cost3 : actionsCost acts3 = 648 := rfl
private theorem seg3 : prun sourceTable 648 c3 = some c4 := by
  simpa only [cost3] using runActions_sound acts3 c3 c4 checked3
private theorem reach4 : prun sourceTable 1632 c0 = some c4 := join_eq reach3 seg3 (by decide)

private def c5 : PZ := ⟨1,428765690689988480629822804,0⟩
private def acts4 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 16, .prim 4, .sweep m1 m1_ok 16, .prim 4, .sweep m0 m0_ok 17, .prim 4, .sweep m1 m1_ok 17, .prim 5, .sweep m2 m2_ok 17, .prim 28, .sweep m0 m0_ok 2, .prim 4, .sweep m1 m1_ok 2, .prim 4, .sweep m0 m0_ok 3, .prim 4, .sweep m1 m1_ok 3, .prim 4, .sweep m0 m0_ok 4, .prim 4, .sweep m1 m1_ok 4, .prim 4, .sweep m0 m0_ok 5]
private theorem checked4 : runActions acts4 c4 = some c5 := by decide +kernel
private theorem cost4 : actionsCost acts4 = 497 := rfl
private theorem seg4 : prun sourceTable 497 c4 = some c5 := by
  simpa only [cost4] using runActions_sound acts4 c4 c5 checked4
private theorem reach5 : prun sourceTable 2129 c0 = some c5 := join_eq reach4 seg4 (by decide)

private def c6 : PZ := ⟨1,1756224269066192828385014928724,0⟩
private def acts5 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 5, .prim 4, .sweep m0 m0_ok 6, .prim 4, .sweep m1 m1_ok 6, .prim 4, .sweep m0 m0_ok 7, .prim 4, .sweep m1 m1_ok 7, .prim 4, .sweep m0 m0_ok 8, .prim 4, .sweep m1 m1_ok 8, .prim 4, .sweep m0 m0_ok 9, .prim 4, .sweep m1 m1_ok 9, .prim 4, .sweep m0 m0_ok 10, .prim 4, .sweep m1 m1_ok 10, .prim 4, .sweep m0 m0_ok 11]
private theorem checked5 : runActions acts5 c5 = some c6 := by decide +kernel
private theorem cost5 : actionsCost acts5 = 432 := rfl
private theorem seg5 : prun sourceTable 432 c5 = some c6 := by
  simpa only [cost5] using runActions_sound acts5 c5 c6 checked5
private theorem reach6 : prun sourceTable 2561 c0 = some c6 := join_eq reach5 seg5 (by decide)

private def c7 : PZ := ⟨1,7193494606095322542296744691324244,0⟩
private def acts6 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 11, .prim 4, .sweep m0 m0_ok 12, .prim 4, .sweep m1 m1_ok 12, .prim 4, .sweep m0 m0_ok 13, .prim 4, .sweep m1 m1_ok 13, .prim 4, .sweep m0 m0_ok 14, .prim 4, .sweep m1 m1_ok 14, .prim 4, .sweep m0 m0_ok 15, .prim 4, .sweep m1 m1_ok 15, .prim 4, .sweep m0 m0_ok 16, .prim 4, .sweep m1 m1_ok 16, .prim 4, .sweep m0 m0_ok 17]
private theorem checked6 : runActions acts6 c6 = some c7 := by decide +kernel
private theorem cost6 : actionsCost acts6 = 720 := rfl
private theorem seg6 : prun sourceTable 720 c6 = some c7 := by
  simpa only [cost6] using runActions_sound acts6 c6 c7 checked6
private theorem reach7 : prun sourceTable 3281 c0 = some c7 := join_eq reach6 seg6 (by decide)

private def c8 : PZ := ⟨1,29464553909866808620795403902611969364,0⟩
private def acts7 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 17, .prim 4, .sweep m0 m0_ok 18, .prim 4, .sweep m1 m1_ok 18, .prim 4, .sweep m0 m0_ok 19, .prim 4, .sweep m1 m1_ok 19, .prim 4, .sweep m0 m0_ok 20, .prim 4, .sweep m1 m1_ok 20, .prim 4, .sweep m0 m0_ok 21, .prim 4, .sweep m1 m1_ok 21, .prim 4, .sweep m0 m0_ok 22, .prim 4, .sweep m1 m1_ok 22, .prim 4, .sweep m0 m0_ok 23]
private theorem checked7 : runActions acts7 c7 = some c8 := by decide +kernel
private theorem cost7 : actionsCost acts7 = 1008 := rfl
private theorem seg7 : prun sourceTable 1008 c7 = some c8 := by
  simpa only [cost7] using runActions_sound acts7 c7 c8 checked7
private theorem reach8 : prun sourceTable 4289 c0 = some c8 := join_eq reach7 seg7 (by decide)

private def c9 : PZ := ⟨1,120686868185792666079838231761094637344084,0⟩
private def acts8 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 23, .prim 4, .sweep m0 m0_ok 24, .prim 4, .sweep m1 m1_ok 24, .prim 4, .sweep m0 m0_ok 25, .prim 4, .sweep m1 m1_ok 25, .prim 4, .sweep m0 m0_ok 26, .prim 4, .sweep m1 m1_ok 26, .prim 4, .sweep m0 m0_ok 27, .prim 4, .sweep m1 m1_ok 27, .prim 4, .sweep m0 m0_ok 28, .prim 4, .sweep m1 m1_ok 28, .prim 4, .sweep m0 m0_ok 29]
private theorem checked8 : runActions acts8 c8 = some c9 := by decide +kernel
private theorem cost8 : actionsCost acts8 = 1296 := rfl
private theorem seg8 : prun sourceTable 1296 c8 = some c9 := by
  simpa only [cost8] using runActions_sound acts8 c8 c9 checked8
private theorem reach9 : prun sourceTable 5585 c0 = some c9 := join_eq reach8 seg8 (by decide)

private def c10 : PZ := ⟨1,495262382950700922268272409971732361778648404,0⟩
private def acts9 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 29, .prim 4, .sweep m0 m0_ok 30, .prim 4, .sweep m1 m1_ok 30, .prim 4, .sweep m0 m0_ok 31, .prim 4, .sweep m1 m1_ok 31, .prim 4, .sweep m0 m0_ok 32, .prim 4, .sweep m1 m1_ok 32, .prim 4, .sweep m0 m0_ok 33, .prim 4, .sweep m1 m1_ok 33, .prim 4, .sweep m0 m0_ok 34, .prim 4, .sweep m1 m1_ok 34, .prim 4, .sweep m0 m0_ok 35]
private theorem checked9 : runActions acts9 c9 = some c10 := by decide +kernel
private theorem cost9 : actionsCost acts9 = 1584 := rfl
private theorem seg9 : prun sourceTable 1584 c9 = some c10 := by
  simpa only [cost9] using runActions_sound acts9 c9 c10 checked9
private theorem reach10 : prun sourceTable 7169 c0 = some c10 := join_eq reach9 seg9 (by decide)

private def c11 : PZ := ⟨4,74800416186738131787234388372841379217975981,349525⟩
private def acts10 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 35, .prim 4, .sweep m0 m0_ok 36, .prim 4, .sweep m1 m1_ok 36, .prim 16, .sweep m0 m0_ok 36, .prim 27, .sweep m0 m0_ok 2, .prim 4, .sweep m1 m1_ok 2, .prim 4, .sweep m0 m0_ok 3, .prim 4, .sweep m1 m1_ok 3, .prim 4, .sweep m0 m0_ok 4, .prim 4, .sweep m1 m1_ok 4, .prim 4, .sweep m0 m0_ok 5, .prim 4, .sweep m1 m1_ok 5]
private theorem checked10 : runActions acts10 c10 = some c11 := by decide +kernel
private theorem cost10 : actionsCost acts10 = 767 := rfl
private theorem seg10 : prun sourceTable 767 c10 = some c11 := by
  simpa only [cost10] using runActions_sound acts10 c10 c11 checked10
private theorem reach11 : prun sourceTable 7936 c0 = some c11 := join_eq reach10 seg10 (by decide)

private def c12 : PZ := ⟨4,18261820358090364205867770598838227348141,5864062014805⟩
private def acts11 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 6, .prim 4, .sweep m1 m1_ok 6, .prim 4, .sweep m0 m0_ok 7, .prim 4, .sweep m1 m1_ok 7, .prim 4, .sweep m0 m0_ok 8, .prim 4, .sweep m1 m1_ok 8, .prim 4, .sweep m0 m0_ok 9, .prim 4, .sweep m1 m1_ok 9, .prim 4, .sweep m0 m0_ok 10, .prim 4, .sweep m1 m1_ok 10, .prim 4, .sweep m0 m0_ok 11, .prim 4, .sweep m1 m1_ok 11]
private theorem checked11 : runActions acts11 c11 = some c12 := by decide +kernel
private theorem cost11 : actionsCost acts11 = 456 := rfl
private theorem seg11 : prun sourceTable 456 c11 = some c12 := by
  simpa only [cost11] using runActions_sound acts11 c11 c12 checked11
private theorem reach12 : prun sourceTable 8392 c0 = some c12 := join_eq reach11 seg11 (by decide)

private def c13 : PZ := ⟨4,4458452235861905323698186181356989101,98382635059784275285⟩
private def acts12 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 12, .prim 4, .sweep m1 m1_ok 12, .prim 4, .sweep m0 m0_ok 13, .prim 4, .sweep m1 m1_ok 13, .prim 4, .sweep m0 m0_ok 14, .prim 4, .sweep m1 m1_ok 14, .prim 4, .sweep m0 m0_ok 15, .prim 4, .sweep m1 m1_ok 15, .prim 4, .sweep m0 m0_ok 16, .prim 4, .sweep m1 m1_ok 16, .prim 4, .sweep m0 m0_ok 17, .prim 4, .sweep m1 m1_ok 17]
private theorem checked12 : runActions acts12 c12 = some c13 := by decide +kernel
private theorem cost12 : actionsCost acts12 = 744 := rfl
private theorem seg12 : prun sourceTable 744 c12 = some c13 := by
  simpa only [cost12] using runActions_sound acts12 c12 c13 checked12
private theorem reach13 : prun sourceTable 9136 c0 = some c13 := join_eq reach12 seg12 (by decide)

private def c14 : PZ := ⟨4,1088489315395972979418502485682861,1650586719047173699865498965⟩
private def acts13 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 18, .prim 4, .sweep m1 m1_ok 18, .prim 4, .sweep m0 m0_ok 19, .prim 4, .sweep m1 m1_ok 19, .prim 4, .sweep m0 m0_ok 20, .prim 4, .sweep m1 m1_ok 20, .prim 4, .sweep m0 m0_ok 21, .prim 4, .sweep m1 m1_ok 21, .prim 4, .sweep m0 m0_ok 22, .prim 4, .sweep m1 m1_ok 22, .prim 4, .sweep m0 m0_ok 23, .prim 4, .sweep m1 m1_ok 23]
private theorem checked13 : runActions acts13 c13 = some c14 := by decide +kernel
private theorem cost13 : actionsCost acts13 = 1032 := rfl
private theorem seg13 : prun sourceTable 1032 c13 = some c14 := by
  simpa only [cost13] using runActions_sound acts13 c13 c14 checked13
private theorem reach14 : prun sourceTable 10168 c0 = some c14 := join_eq reach13 seg13 (by decide)

private def c15 : PZ := ⟨4,265744461766594965678345333421,27692249912185747352162647089173845⟩
private def acts14 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 24, .prim 4, .sweep m1 m1_ok 24, .prim 4, .sweep m0 m0_ok 25, .prim 4, .sweep m1 m1_ok 25, .prim 4, .sweep m0 m0_ok 26, .prim 4, .sweep m1 m1_ok 26, .prim 4, .sweep m0 m0_ok 27, .prim 4, .sweep m1 m1_ok 27, .prim 4, .sweep m0 m0_ok 28, .prim 4, .sweep m1 m1_ok 28, .prim 4, .sweep m0 m0_ok 29, .prim 4, .sweep m1 m1_ok 29]
private theorem checked14 : runActions acts14 c14 = some c15 := by decide +kernel
private theorem cost14 : actionsCost acts14 = 1320 := rfl
private theorem seg14 : prun sourceTable 1320 c14 = some c15 := by
  simpa only [cost14] using runActions_sound acts14 c14 c15 checked14
private theorem reach15 : prun sourceTable 11488 c0 = some c15 := join_eq reach14 seg14 (by decide)

private def c16 : PZ := ⟨4,64879018985985099042564781,464598858302721315448660797346840864707925⟩
private def acts15 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 30, .prim 4, .sweep m1 m1_ok 30, .prim 4, .sweep m0 m0_ok 31, .prim 4, .sweep m1 m1_ok 31, .prim 4, .sweep m0 m0_ok 32, .prim 4, .sweep m1 m1_ok 32, .prim 4, .sweep m0 m0_ok 33, .prim 4, .sweep m1 m1_ok 33, .prim 4, .sweep m0 m0_ok 34, .prim 4, .sweep m1 m1_ok 34, .prim 4, .sweep m0 m0_ok 35, .prim 4, .sweep m1 m1_ok 35]
private theorem checked15 : runActions acts15 c15 = some c16 := by decide +kernel
private theorem cost15 : actionsCost acts15 = 1608 := rfl
private theorem seg15 : prun sourceTable 1608 c15 = some c16 := by
  simpa only [cost15] using runActions_sound acts15 c15 c16 checked15
private theorem reach16 : prun sourceTable 13096 c0 = some c16 := join_eq reach15 seg15 (by decide)

private def c17 : PZ := ⟨4,15839604244625268320941,7794675399098148897086319107820176104831640229205⟩
private def acts16 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 36, .prim 4, .sweep m1 m1_ok 36, .prim 4, .sweep m0 m0_ok 37, .prim 4, .sweep m1 m1_ok 37, .prim 4, .sweep m0 m0_ok 38, .prim 4, .sweep m1 m1_ok 38, .prim 4, .sweep m0 m0_ok 39, .prim 4, .sweep m1 m1_ok 39, .prim 4, .sweep m0 m0_ok 40, .prim 4, .sweep m1 m1_ok 40, .prim 4, .sweep m0 m0_ok 41, .prim 4, .sweep m1 m1_ok 41]
private theorem checked16 : runActions acts16 c16 = some c17 := by decide +kernel
private theorem cost16 : actionsCost acts16 = 1896 := rfl
private theorem seg16 : prun sourceTable 1896 c16 = some c17 := by
  simpa only [cost16] using runActions_sound acts16 c16 c17 checked16
private theorem reach17 : prun sourceTable 14992 c0 = some c17 := join_eq reach16 seg16 (by decide)

private def c18 : PZ := ⟨4,3867090880035465901,130772952820555849246578946316826383668799071759667385685⟩
private def acts17 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 42, .prim 4, .sweep m1 m1_ok 42, .prim 4, .sweep m0 m0_ok 43, .prim 4, .sweep m1 m1_ok 43, .prim 4, .sweep m0 m0_ok 44, .prim 4, .sweep m1 m1_ok 44, .prim 4, .sweep m0 m0_ok 45, .prim 4, .sweep m1 m1_ok 45, .prim 4, .sweep m0 m0_ok 46, .prim 4, .sweep m1 m1_ok 46, .prim 4, .sweep m0 m0_ok 47, .prim 4, .sweep m1 m1_ok 47]
private theorem checked17 : runActions acts17 c17 = some c18 := by decide +kernel
private theorem cost17 : actionsCost acts17 = 2184 := rfl
private theorem seg17 : prun sourceTable 2184 c17 = some c18 := by
  simpa only [cost17] using runActions_sound acts17 c17 c18 checked17
private theorem reach18 : prun sourceTable 17176 c0 = some c18 := join_eq reach17 seg17 (by decide)

private def c19 : PZ := ⟨4,944113984383661,2194006076428274722873292243409800673310314487511439817798145365⟩
private def acts18 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 48, .prim 4, .sweep m1 m1_ok 48, .prim 4, .sweep m0 m0_ok 49, .prim 4, .sweep m1 m1_ok 49, .prim 4, .sweep m0 m0_ok 50, .prim 4, .sweep m1 m1_ok 50, .prim 4, .sweep m0 m0_ok 51, .prim 4, .sweep m1 m1_ok 51, .prim 4, .sweep m0 m0_ok 52, .prim 4, .sweep m1 m1_ok 52, .prim 4, .sweep m0 m0_ok 53, .prim 4, .sweep m1 m1_ok 53]
private theorem checked18 : runActions acts18 c18 = some c19 := by decide +kernel
private theorem cost18 : actionsCost acts18 = 2472 := rfl
private theorem seg18 : prun sourceTable 2472 c18 = some c19 := by
  simpa only [cost18] using runActions_sound acts18 c18 c19 checked18
private theorem reach19 : prun sourceTable 19648 c0 = some c19 := join_eq reach18 seg18 (by decide)

private def c20 : PZ := ⟨4,230496578221,36809313849549673532985364598810802413072581184908728294200129193596245⟩
private def acts19 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 54, .prim 4, .sweep m1 m1_ok 54, .prim 4, .sweep m0 m0_ok 55, .prim 4, .sweep m1 m1_ok 55, .prim 4, .sweep m0 m0_ok 56, .prim 4, .sweep m1 m1_ok 56, .prim 4, .sweep m0 m0_ok 57, .prim 4, .sweep m1 m1_ok 57, .prim 4, .sweep m0 m0_ok 58, .prim 4, .sweep m1 m1_ok 58, .prim 4, .sweep m0 m0_ok 59, .prim 4, .sweep m1 m1_ok 59]
private theorem checked19 : runActions acts19 c19 = some c20 := by decide +kernel
private theorem cost19 : actionsCost acts19 = 2760 := rfl
private theorem seg19 : prun sourceTable 2760 c19 = some c20 := by
  simpa only [cost19] using runActions_sound acts19 c19 c20 checked19
private theorem reach20 : prun sourceTable 22408 c0 = some c20 := join_eq reach19 seg19 (by decide)

private def c21 : PZ := ⟨4,56273581,617557809265686375592378586713002175217439918216749674877107114708870024746325⟩
private def acts20 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 60, .prim 4, .sweep m1 m1_ok 60, .prim 4, .sweep m0 m0_ok 61, .prim 4, .sweep m1 m1_ok 61, .prim 4, .sweep m0 m0_ok 62, .prim 4, .sweep m1 m1_ok 62, .prim 4, .sweep m0 m0_ok 63, .prim 4, .sweep m1 m1_ok 63, .prim 4, .sweep m0 m0_ok 64, .prim 4, .sweep m1 m1_ok 64, .prim 4, .sweep m0 m0_ok 65, .prim 4, .sweep m1 m1_ok 65]
private theorem checked20 : runActions acts20 c20 = some c21 := by decide +kernel
private theorem cost20 : actionsCost acts20 = 3048 := rfl
private theorem seg20 : prun sourceTable 3048 c20 = some c21 := by
  simpa only [cost20] using runActions_sound acts20 c20 c21 checked20
private theorem reach21 : prun sourceTable 25456 c0 = some c21 := join_eq reach20 seg20 (by decide)

private def c22 : PZ := ⟨4,13741,10360900758537221711570463503058767502092836474944744113342999518607489521094445323605⟩
private def acts21 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 66, .prim 4, .sweep m1 m1_ok 66, .prim 4, .sweep m0 m0_ok 67, .prim 4, .sweep m1 m1_ok 67, .prim 4, .sweep m0 m0_ok 68, .prim 4, .sweep m1 m1_ok 68, .prim 4, .sweep m0 m0_ok 69, .prim 4, .sweep m1 m1_ok 69, .prim 4, .sweep m0 m0_ok 70, .prim 4, .sweep m1 m1_ok 70, .prim 4, .sweep m0 m0_ok 71, .prim 4, .sweep m1 m1_ok 71]
private theorem checked21 : runActions acts21 c21 = some c22 := by decide +kernel
private theorem cost21 : actionsCost acts21 = 3336 := rfl
private theorem seg21 : prun sourceTable 3336 c21 = some c22 := by
  simpa only [cost21] using runActions_sound acts21 c21 c22 checked21
private theorem reach22 : prun sourceTable 28792 c0 = some c22 := join_eq reach21 seg21 (by decide)

private def c23 : PZ := ⟨1,13645424993472610796550228184758287841496769613036884964261292823408548866681338149153851921748,0⟩
private def acts22 : List (Action sourceTable) := [.prim 4, .sweep m0 m0_ok 72, .prim 4, .sweep m1 m1_ok 72, .prim 4, .sweep m0 m0_ok 73, .prim 4, .sweep m1 m1_ok 73, .prim 5, .sweep m2 m2_ok 73, .prim 28, .sweep m0 m0_ok 2, .prim 4, .sweep m1 m1_ok 2, .prim 4, .sweep m0 m0_ok 3, .prim 4, .sweep m1 m1_ok 3, .prim 4, .sweep m0 m0_ok 4, .prim 4, .sweep m1 m1_ok 4, .prim 4, .sweep m0 m0_ok 5]
private theorem checked22 : runActions acts22 c22 = some c23 := by decide +kernel
private theorem cost22 : actionsCost acts22 = 1617 := rfl
private theorem seg22 : prun sourceTable 1617 c22 = some c23 := by
  simpa only [cost22] using runActions_sound acts22 c22 c23 checked22
private theorem reach23 : prun sourceTable 30409 c0 = some c23 := join_eq reach22 seg22 (by decide)

private def c24 : PZ := ⟨1,55891660773263813822669734644769946998770768334999080813614255404681416157926761058945902732203348,0⟩
private def acts23 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 5, .prim 4, .sweep m0 m0_ok 6, .prim 4, .sweep m1 m1_ok 6, .prim 4, .sweep m0 m0_ok 7, .prim 4, .sweep m1 m1_ok 7, .prim 4, .sweep m0 m0_ok 8, .prim 4, .sweep m1 m1_ok 8, .prim 4, .sweep m0 m0_ok 9, .prim 4, .sweep m1 m1_ok 9, .prim 4, .sweep m0 m0_ok 10, .prim 4, .sweep m1 m1_ok 10, .prim 4, .sweep m0 m0_ok 11]
private theorem checked23 : runActions acts23 c23 = some c24 := by decide +kernel
private theorem cost23 : actionsCost acts23 = 432 := rfl
private theorem seg23 : prun sourceTable 432 c23 = some c24 := by
  simpa only [cost23] using runActions_sound acts23 c23 c24 checked23
private theorem reach24 : prun sourceTable 30841 c0 = some c24 := join_eq reach23 seg23 (by decide)

private def c25 : PZ := ⟨1,228932242527288581417655233104977702906965067100156235012563990137575080582868013494159649314648184148,0⟩
private def acts24 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 11, .prim 4, .sweep m0 m0_ok 12, .prim 4, .sweep m1 m1_ok 12, .prim 4, .sweep m0 m0_ok 13, .prim 4, .sweep m1 m1_ok 13, .prim 4, .sweep m0 m0_ok 14, .prim 4, .sweep m1 m1_ok 14, .prim 4, .sweep m0 m0_ok 15, .prim 4, .sweep m1 m1_ok 15, .prim 4, .sweep m0 m0_ok 16, .prim 4, .sweep m1 m1_ok 16, .prim 4, .sweep m0 m0_ok 17]
private theorem checked24 : runActions acts24 c24 = some c25 := by decide +kernel
private theorem cost24 : actionsCost acts24 = 720 := rfl
private theorem seg24 : prun sourceTable 720 c24 = some c25 := by
  simpa only [cost24] using runActions_sound acts24 c24 c25 checked24
private theorem reach25 : prun sourceTable 31561 c0 = some c25 := join_eq reach24 seg24 (by decide)

private def c26 : PZ := ⟨1,937706465391774029486715834797988671106928914842239938611462103603507530067430683639565471530445910136148,0⟩
private def acts25 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 17, .prim 4, .sweep m0 m0_ok 18, .prim 4, .sweep m1 m1_ok 18, .prim 4, .sweep m0 m0_ok 19, .prim 4, .sweep m1 m1_ok 19, .prim 4, .sweep m0 m0_ok 20, .prim 4, .sweep m1 m1_ok 20, .prim 4, .sweep m0 m0_ok 21, .prim 4, .sweep m1 m1_ok 21, .prim 4, .sweep m0 m0_ok 22, .prim 4, .sweep m1 m1_ok 22, .prim 4, .sweep m0 m0_ok 23]
private theorem checked25 : runActions acts25 c25 = some c26 := by decide +kernel
private theorem cost25 : actionsCost acts25 = 1008 := rfl
private theorem seg25 : prun sourceTable 1008 c25 = some c26 := by
  simpa only [cost25] using runActions_sound acts25 c25 c26 checked25
private theorem reach26 : prun sourceTable 32569 c0 = some c26 := join_eq reach25 seg25 (by decide)

private def c27 : PZ := ⟨1,3840845682244706424777588059332561596853980835193814788552548776359966843211567058405629231646082443928491348,0⟩
private def acts26 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 23, .prim 4, .sweep m0 m0_ok 24, .prim 4, .sweep m1 m1_ok 24, .prim 4, .sweep m0 m0_ok 25, .prim 4, .sweep m1 m1_ok 25, .prim 4, .sweep m0 m0_ok 26, .prim 4, .sweep m1 m1_ok 26, .prim 4, .sweep m0 m0_ok 27, .prim 4, .sweep m1 m1_ok 27, .prim 4, .sweep m0 m0_ok 28, .prim 4, .sweep m1 m1_ok 28, .prim 4, .sweep m0 m0_ok 29]
private theorem checked26 : runActions acts26 c26 = some c27 := by decide +kernel
private theorem cost26 : actionsCost acts26 = 1296 := rfl
private theorem seg26 : prun sourceTable 1296 c26 = some c27 := by
  simpa only [cost26] using runActions_sound acts26 c26 c27 checked26
private theorem reach27 : prun sourceTable 33865 c0 = some c27 := join_eq reach26 seg26 (by decide)

private def c28 : PZ := ⟨1,15732103914474317515889000691026172300713905500953865373911239787970425118765440365391462587835031979058317841748,0⟩
private def acts27 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 29, .prim 4, .sweep m0 m0_ok 30, .prim 4, .sweep m1 m1_ok 30, .prim 4, .sweep m0 m0_ok 31, .prim 4, .sweep m1 m1_ok 31, .prim 4, .sweep m0 m0_ok 32, .prim 4, .sweep m1 m1_ok 32, .prim 4, .sweep m0 m0_ok 33, .prim 4, .sweep m1 m1_ok 33, .prim 4, .sweep m0 m0_ok 34, .prim 4, .sweep m1 m1_ok 34, .prim 4, .sweep m0 m0_ok 35]
private theorem checked27 : runActions acts27 c27 = some c28 := by decide +kernel
private theorem cost27 : actionsCost acts27 = 1584 := rfl
private theorem seg27 : prun sourceTable 1584 c27 = some c28 := by
  simpa only [cost27] using runActions_sound acts27 c27 c28 checked27
private theorem reach28 : prun sourceTable 35449 c0 = some c28 := join_eq reach27 seg27 (by decide)

private def c29 : PZ := ⟨1,64438697633686804545081346830443201743724156931907032571540438171542446831267592818544587242558679473112169472939348,0⟩
private def acts28 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 35, .prim 4, .sweep m0 m0_ok 36, .prim 4, .sweep m1 m1_ok 36, .prim 4, .sweep m0 m0_ok 37, .prim 4, .sweep m1 m1_ok 37, .prim 4, .sweep m0 m0_ok 38, .prim 4, .sweep m1 m1_ok 38, .prim 4, .sweep m0 m0_ok 39, .prim 4, .sweep m1 m1_ok 39, .prim 4, .sweep m0 m0_ok 40, .prim 4, .sweep m1 m1_ok 40, .prim 4, .sweep m0 m0_ok 41]
private theorem checked28 : runActions acts28 c28 = some c29 := by decide +kernel
private theorem cost28 : actionsCost acts28 = 1872 := rfl
private theorem seg28 : prun sourceTable 1872 c28 = some c29 := by
  simpa only [cost28] using runActions_sound acts28 c28 c29 checked28
private theorem reach29 : prun sourceTable 37321 c0 = some c29 := join_eq reach28 seg28 (by decide)

private def c30 : PZ := ⟨1,263940905507581151416653196617495354342294146793091205413029635012119913881114346642151590853041855576814808883736696148,0⟩
private def acts29 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 41, .prim 4, .sweep m0 m0_ok 42, .prim 4, .sweep m1 m1_ok 42, .prim 4, .sweep m0 m0_ok 43, .prim 4, .sweep m1 m1_ok 43, .prim 4, .sweep m0 m0_ok 44, .prim 4, .sweep m1 m1_ok 44, .prim 4, .sweep m0 m0_ok 45, .prim 4, .sweep m1 m1_ok 45, .prim 4, .sweep m0 m0_ok 46, .prim 4, .sweep m1 m1_ok 46, .prim 4, .sweep m0 m0_ok 47]
private theorem checked29 : runActions acts29 c29 = some c30 := by decide +kernel
private theorem cost29 : actionsCost acts29 = 2160 := rfl
private theorem seg29 : prun sourceTable 2160 c29 = some c30 := by
  simpa only [cost29] using runActions_sound acts29 c29 c30 checked29
private theorem reach30 : prun sourceTable 39481 c0 = some c30 := join_eq reach29 seg29 (by decide)

private def c31 : PZ := ⟨1,1081101948959052396202611493345260971386036825264501577371773771950503994300496593402765007507964326056806484212225880184148,0⟩
private def acts30 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 47, .prim 4, .sweep m0 m0_ok 48, .prim 4, .sweep m1 m1_ok 48, .prim 4, .sweep m0 m0_ok 49, .prim 4, .sweep m1 m1_ok 49, .prim 4, .sweep m0 m0_ok 50, .prim 4, .sweep m1 m1_ok 50, .prim 4, .sweep m0 m0_ok 51, .prim 4, .sweep m1 m1_ok 51, .prim 4, .sweep m0 m0_ok 52, .prim 4, .sweep m1 m1_ok 52, .prim 4, .sweep m0 m0_ok 53]
private theorem checked30 : runActions acts30 c30 = some c31 := by decide +kernel
private theorem cost30 : actionsCost acts30 = 2448 := rfl
private theorem seg30 : prun sourceTable 2448 c30 = some c31 := by
  simpa only [cost30] using runActions_sound acts30 c30 c31 checked30
private theorem reach31 : prun sourceTable 41929 c0 = some c31 := join_eq reach30 seg30 (by decide)

private def c32 : PZ := ⟨1,4428193582936278614845896676742188938797206836283398460988386024310585607294274997765289062491651283802215122206690061214635348,0⟩
private def acts31 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 53, .prim 4, .sweep m0 m0_ok 54, .prim 4, .sweep m1 m1_ok 54, .prim 4, .sweep m0 m0_ok 55, .prim 4, .sweep m1 m1_ok 55, .prim 4, .sweep m0 m0_ok 56, .prim 4, .sweep m1 m1_ok 56, .prim 4, .sweep m0 m0_ok 57, .prim 4, .sweep m1 m1_ok 57, .prim 4, .sweep m0 m0_ok 58, .prim 4, .sweep m1 m1_ok 58, .prim 4, .sweep m0 m0_ok 59]
private theorem checked31 : runActions acts31 c31 = some c32 := by decide +kernel
private theorem cost31 : actionsCost acts31 = 2736 := rfl
private theorem seg31 : prun sourceTable 2736 c31 = some c32 := by
  simpa only [cost31] using runActions_sound acts31 c31 c32 checked31
private theorem reach32 : prun sourceTable 44665 c0 = some c32 := join_eq reach31 seg31 (by decide)

private def c33 : PZ := ⟨1,18137880915706997206408792787936005893313359201416801331022505787893398906652307710057516341477749506886450592586744450121255441748,0⟩
private def acts32 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 59, .prim 4, .sweep m0 m0_ok 60, .prim 4, .sweep m1 m1_ok 60, .prim 4, .sweep m0 m0_ok 61, .prim 4, .sweep m1 m1_ok 61, .prim 4, .sweep m0 m0_ok 62, .prim 4, .sweep m1 m1_ok 62, .prim 4, .sweep m0 m0_ok 63, .prim 4, .sweep m1 m1_ok 63, .prim 4, .sweep m0 m0_ok 64, .prim 4, .sweep m1 m1_ok 64, .prim 4, .sweep m0 m0_ok 65]
private theorem checked32 : runActions acts32 c32 = some c33 := by decide +kernel
private theorem cost32 : actionsCost acts32 = 3024 := rfl
private theorem seg32 : prun sourceTable 3024 c32 = some c33 := by
  simpa only [cost32] using runActions_sound acts32 c32 c33 checked32
private theorem reach33 : prun sourceTable 47689 c0 = some c33 := join_eq reach32 seg32 (by decide)

private def c34 : PZ := ⟨1,74292760230735860557450415259385880139011519289023934994351684646131713995888587562485953226374941436820251033011036551675608458155348,0⟩
private def acts33 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 65, .prim 4, .sweep m0 m0_ok 66, .prim 4, .sweep m1 m1_ok 66, .prim 4, .sweep m0 m0_ok 67, .prim 4, .sweep m1 m1_ok 67, .prim 4, .sweep m0 m0_ok 68, .prim 4, .sweep m1 m1_ok 68, .prim 4, .sweep m0 m0_ok 69, .prim 4, .sweep m1 m1_ok 69, .prim 4, .sweep m0 m0_ok 70, .prim 4, .sweep m1 m1_ok 70, .prim 4, .sweep m0 m0_ok 71]
private theorem checked33 : runActions acts33 c33 = some c34 := by decide +kernel
private theorem cost33 : actionsCost acts33 = 3312 := rfl
private theorem seg33 : prun sourceTable 3312 c33 = some c34 := by
  simpa only [cost33] using runActions_sound acts33 c33 c34 checked33
private theorem reach34 : prun sourceTable 51001 c0 = some c34 := join_eq reach33 seg33 (by decide)

private def c35 : PZ := ⟨1,304303145905094084843316900902444565049391183355411301198936188780109046112009803385349259084482132890007212402304514987782617737146488148,0⟩
private def acts34 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 71, .prim 4, .sweep m0 m0_ok 72, .prim 4, .sweep m1 m1_ok 72, .prim 4, .sweep m0 m0_ok 73, .prim 4, .sweep m1 m1_ok 73, .prim 4, .sweep m0 m0_ok 74, .prim 4, .sweep m1 m1_ok 74, .prim 4, .sweep m0 m0_ok 75, .prim 4, .sweep m1 m1_ok 75, .prim 4, .sweep m0 m0_ok 76, .prim 4, .sweep m1 m1_ok 76, .prim 4, .sweep m0 m0_ok 77]
private theorem checked34 : runActions acts34 c34 = some c35 := by decide +kernel
private theorem cost34 : actionsCost acts34 = 3600 := rfl
private theorem seg34 : prun sourceTable 3600 c34 = some c35 := by
  simpa only [cost34] using runActions_sound acts34 c34 c35 checked34
private theorem reach35 : prun sourceTable 54601 c0 = some c35 := join_eq reach34 seg34 (by decide)

private def c36 : PZ := ⟨1,1246425685627265371518226026096412938442312118268372753795367567652584495752065020049736598872100771741058896659690674538659164937849352312148,0⟩
private def acts35 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 77, .prim 4, .sweep m0 m0_ok 78, .prim 4, .sweep m1 m1_ok 78, .prim 4, .sweep m0 m0_ok 79, .prim 4, .sweep m1 m1_ok 79, .prim 4, .sweep m0 m0_ok 80, .prim 4, .sweep m1 m1_ok 80, .prim 4, .sweep m0 m0_ok 81, .prim 4, .sweep m1 m1_ok 81, .prim 4, .sweep m0 m0_ok 82, .prim 4, .sweep m1 m1_ok 82, .prim 4, .sweep m0 m0_ok 83]
private theorem checked35 : runActions acts35 c35 = some c36 := by decide +kernel
private theorem cost35 : actionsCost acts35 = 3888 := rfl
private theorem seg35 : prun sourceTable 3888 c35 = some c36 := by
  simpa only [cost35] using runActions_sound acts35 c35 c36 checked35
private theorem reach36 : prun sourceTable 58489 c0 = some c36 := join_eq reach35 seg35 (by decide)

private def c37 : PZ := ⟨1,5105359608329278961738653802890907395957542486765581287462974635920215740668811797442930600664556284981475669651242433004584668491534745887659348,0⟩
private def acts36 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 83, .prim 4, .sweep m0 m0_ok 84, .prim 4, .sweep m1 m1_ok 84, .prim 4, .sweep m0 m0_ok 85, .prim 4, .sweep m1 m1_ok 85, .prim 4, .sweep m0 m0_ok 86, .prim 4, .sweep m1 m1_ok 86, .prim 4, .sweep m0 m0_ok 87, .prim 4, .sweep m1 m1_ok 87, .prim 4, .sweep m0 m0_ok 88, .prim 4, .sweep m1 m1_ok 88, .prim 4, .sweep m0 m0_ok 89]
private theorem checked36 : runActions acts36 c36 = some c37 := by decide +kernel
private theorem cost36 : actionsCost acts36 = 4176 := rfl
private theorem seg36 : prun sourceTable 4176 c36 = some c37 := by
  simpa only [cost36] using runActions_sound acts36 c36 c37 checked36
private theorem reach37 : prun sourceTable 62665 c0 = some c37 := join_eq reach36 seg36 (by decide)

private def c38 : PZ := ⟨1,20911552955716726627281525976641158335191534274768387260848543592861065366096472903372834980233536727714367814989037973496734793288477494114568721748,0⟩
private def acts37 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 89, .prim 4, .sweep m0 m0_ok 90, .prim 4, .sweep m1 m1_ok 90, .prim 4, .sweep m0 m0_ok 91, .prim 4, .sweep m1 m1_ok 91, .prim 4, .sweep m0 m0_ok 92, .prim 4, .sweep m1 m1_ok 92, .prim 4, .sweep m0 m0_ok 93, .prim 4, .sweep m1 m1_ok 93, .prim 4, .sweep m0 m0_ok 94, .prim 4, .sweep m1 m1_ok 94, .prim 4, .sweep m0 m0_ok 95]
private theorem checked37 : runActions acts37 c37 = some c38 := by decide +kernel
private theorem cost37 : actionsCost acts37 = 4464 := rfl
private theorem seg37 : prun sourceTable 4464 c37 = some c38 := by
  simpa only [cost37] using runActions_sound acts37 c37 c38 checked37
private theorem reach38 : prun sourceTable 67129 c0 = some c38 := join_eq reach37 seg37 (by decide)

private def c39 : PZ := ⟨1,85653720906615712265345130400349721815035060563083191795980822925175017867712495903582427782330925686749714540747204741842839683152650752063139111851348,0⟩
private def acts38 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 95, .prim 4, .sweep m0 m0_ok 96, .prim 4, .sweep m1 m1_ok 96, .prim 4, .sweep m0 m0_ok 97, .prim 4, .sweep m1 m1_ok 97, .prim 4, .sweep m0 m0_ok 98, .prim 4, .sweep m1 m1_ok 98, .prim 4, .sweep m0 m0_ok 99, .prim 4, .sweep m1 m1_ok 99, .prim 4, .sweep m0 m0_ok 100, .prim 4, .sweep m1 m1_ok 100, .prim 4, .sweep m0 m0_ok 101]
private theorem checked38 : runActions acts38 c38 = some c39 := by decide +kernel
private theorem cost38 : actionsCost acts38 = 4752 := rfl
private theorem seg38 : prun sourceTable 4752 c38 = some c39 := by
  simpa only [cost38] using runActions_sound acts38 c38 c39 checked38
private theorem reach39 : prun sourceTable 71881 c0 = some c39 := join_eq reach38 seg38 (by decide)

private def c40 : PZ := ⟨1,350837640833497957438853654581831256022512548901903324074280475016792338016227241754728974237804190992160104129208786014696489616477803740498942453821560148,0⟩
private def acts39 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 101, .prim 4, .sweep m0 m0_ok 102, .prim 4, .sweep m1 m1_ok 102, .prim 4, .sweep m0 m0_ok 103, .prim 4, .sweep m1 m1_ok 103, .prim 4, .sweep m0 m0_ok 104, .prim 4, .sweep m1 m1_ok 104, .prim 4, .sweep m0 m0_ok 105, .prim 4, .sweep m1 m1_ok 105, .prim 4, .sweep m0 m0_ok 106, .prim 4, .sweep m1 m1_ok 106, .prim 4, .sweep m0 m0_ok 107]
private theorem checked39 : runActions acts39 c39 = some c40 := by decide +kernel
private theorem cost39 : actionsCost acts39 = 5040 := rfl
private theorem seg39 : prun sourceTable 5040 c39 = some c40 := by
  simpa only [cost39] using runActions_sound acts39 c39 c40 checked39
private theorem reach40 : prun sourceTable 76921 c0 = some c40 := join_eq reach39 seg39 (by decide)

private def c41 : PZ := ⟨1,1437030976854007633669552320220764133288567648950616071081607456297354371117219002806447078264204363086429507222490939760470184288171150943996787624690790520148,0⟩
private def acts40 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 107, .prim 4, .sweep m0 m0_ok 108, .prim 4, .sweep m1 m1_ok 108, .prim 4, .sweep m0 m0_ok 109, .prim 4, .sweep m1 m1_ok 109, .prim 4, .sweep m0 m0_ok 110, .prim 4, .sweep m1 m1_ok 110, .prim 4, .sweep m0 m0_ok 111, .prim 4, .sweep m1 m1_ok 111, .prim 4, .sweep m0 m0_ok 112, .prim 4, .sweep m1 m1_ok 112, .prim 4, .sweep m0 m0_ok 113]
private theorem checked40 : runActions acts40 c40 = some c41 := by decide +kernel
private theorem cost40 : actionsCost acts40 = 5328 := rfl
private theorem seg40 : prun sourceTable 5328 c40 = some c41 := by
  simpa only [cost40] using runActions_sound acts40 c40 c41 checked40
private theorem reach41 : prun sourceTable 82249 c0 = some c41 := join_eq reach40 seg40 (by decide)

private def c42 : PZ := ⟨1,5886078881194015267640527403818992608328753614353056191046346796778194632664328170318468720103414105609492612373168669917856936885996984713763139681602267931563348,0⟩
private def acts41 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 113, .prim 4, .sweep m0 m0_ok 114, .prim 4, .sweep m1 m1_ok 114, .prim 4, .sweep m0 m0_ok 115, .prim 4, .sweep m1 m1_ok 115, .prim 4, .sweep m0 m0_ok 116, .prim 4, .sweep m1 m1_ok 116, .prim 4, .sweep m0 m0_ok 117, .prim 4, .sweep m1 m1_ok 117, .prim 4, .sweep m0 m0_ok 118, .prim 4, .sweep m1 m1_ok 118, .prim 4, .sweep m0 m0_ok 119]
private theorem checked41 : runActions acts41 c41 = some c42 := by decide +kernel
private theorem cost41 : actionsCost acts41 = 5616 := rfl
private theorem seg41 : prun sourceTable 5616 c41 = some c42 := by
  simpa only [cost41] using runActions_sound acts41 c41 c42 checked41
private theorem reach42 : prun sourceTable 87865 c0 = some c42 := join_eq reach41 seg41 (by decide)

private def c43 : PZ := ⟨1,24109379097370688717983227090883244391685246762238185920106106425298523127840704128604248703901380766256011049293767676163387635613704258558255062876839724307761681748,0⟩
private def acts42 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 119, .prim 4, .sweep m0 m0_ok 120, .prim 4, .sweep m1 m1_ok 120, .prim 4, .sweep m0 m0_ok 121, .prim 4, .sweep m1 m1_ok 121, .prim 4, .sweep m0 m0_ok 122, .prim 4, .sweep m1 m1_ok 122, .prim 4, .sweep m0 m0_ok 123, .prim 4, .sweep m1 m1_ok 123, .prim 4, .sweep m0 m0_ok 124, .prim 4, .sweep m1 m1_ok 124, .prim 4, .sweep m0 m0_ok 125]
private theorem checked42 : runActions acts42 c42 = some c43 := by decide +kernel
private theorem cost42 : actionsCost acts42 = 5904 := rfl
private theorem seg42 : prun sourceTable 5904 c42 = some c43 := by
  simpa only [cost42] using runActions_sound acts42 c42 c43 checked42
private theorem reach43 : prun sourceTable 93769 c0 = some c43 := join_eq reach42 seg42 (by decide)

private def c44 : PZ := ⟨1,98752016782866944304508041454339606116587872698055628197444829151943936054376884526565103474426724735418616904264866188538084862392563391154689351679489274626378458027348,0⟩
private def acts43 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 125, .prim 4, .sweep m0 m0_ok 126, .prim 4, .sweep m1 m1_ok 126, .prim 4, .sweep m0 m0_ok 127, .prim 4, .sweep m1 m1_ok 127, .prim 4, .sweep m0 m0_ok 128, .prim 4, .sweep m1 m1_ok 128, .prim 4, .sweep m0 m0_ok 129, .prim 4, .sweep m1 m1_ok 129, .prim 4, .sweep m0 m0_ok 130, .prim 4, .sweep m1 m1_ok 130, .prim 4, .sweep m0 m0_ok 131]
private theorem checked43 : runActions acts43 c43 = some c44 := by decide +kernel
private theorem cost43 : actionsCost acts43 = 6192 := rfl
private theorem seg43 : prun sourceTable 6192 c43 = some c44 := by
  simpa only [cost43] using runActions_sound acts43 c43 c44 checked43
private theorem reach44 : prun sourceTable 99961 c0 = some c44 := join_eq reach43 seg43 (by decide)

private def c45 : PZ := ⟨1,404488261356724736826411244050613532952680450306949509744945640624615497740243548782468758129800918169455756840833096209727597780677867966744579492028850391057741030305912148,0⟩
private def acts44 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 131, .prim 4, .sweep m0 m0_ok 132, .prim 4, .sweep m1 m1_ok 132, .prim 4, .sweep m0 m0_ok 133, .prim 4, .sweep m1 m1_ok 133, .prim 4, .sweep m0 m0_ok 134, .prim 4, .sweep m1 m1_ok 134, .prim 4, .sweep m0 m0_ok 135, .prim 4, .sweep m1 m1_ok 135, .prim 4, .sweep m0 m0_ok 136, .prim 4, .sweep m1 m1_ok 136, .prim 4, .sweep m0 m0_ok 137]
private theorem checked44 : runActions acts44 c44 = some c45 := by decide +kernel
private theorem cost44 : actionsCost acts44 = 6480 := rfl
private theorem seg44 : prun sourceTable 6480 c44 = some c45 := by
  simpa only [cost44] using runActions_sound acts44 c44 c45 checked44
private theorem reach45 : prun sourceTable 106441 c0 = some c45 := join_eq reach44 seg44 (by decide)

private def c46 : PZ := ⟨1,1656794221434564284848872075075319128948251327652196928797666811041624749298000906379358228425624295830526168228716196060340816883352586886469684492065677613032706422982258808148,0⟩
private def acts45 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 137, .prim 4, .sweep m0 m0_ok 138, .prim 4, .sweep m1 m1_ok 138, .prim 4, .sweep m0 m0_ok 139, .prim 4, .sweep m1 m1_ok 139, .prim 4, .sweep m0 m0_ok 140, .prim 4, .sweep m1 m1_ok 140, .prim 4, .sweep m0 m0_ok 141, .prim 4, .sweep m1 m1_ok 141, .prim 4, .sweep m0 m0_ok 142, .prim 4, .sweep m1 m1_ok 142, .prim 4, .sweep m0 m0_ok 143]
private theorem checked45 : runActions acts45 c45 = some c46 := by decide +kernel
private theorem cost45 : actionsCost acts45 = 6768 := rfl
private theorem seg45 : prun sourceTable 6768 c45 = some c46 := by
  simpa only [cost45] using runActions_sound acts45 c45 c46 checked45
private theorem reach46 : prun sourceTable 113209 c0 = some c46 := join_eq reach45 seg45 (by decide)

private def c47 : PZ := ⟨5,1,1383171856293664319504135954563720383670815410747478966665219109896884270470969382133235682982367931429399295537100263060798383691803925102628958278037987895687060601133836507895114⟩
private def acts46 : List (Action sourceTable) := [.prim 4, .sweep m1 m1_ok 143, .prim 4, .sweep m0 m0_ok 144, .prim 4, .sweep m1 m1_ok 144, .prim 4, .sweep m0 m0_ok 145, .prim 4, .sweep m1 m1_ok 145, .prim 4, .sweep m0 m0_ok 146, .prim 4, .sweep m1 m1_ok 146, .prim 4, .sweep m0 m0_ok 147, .prim 4, .sweep m1 m1_ok 147, .prim 4, .sweep m0 m0_ok 148, .prim 4, .sweep m1 m1_ok 148, .prim 10]
private theorem checked46 : runActions acts46 c46 = some c47 := by decide +kernel
private theorem cost46 : actionsCost acts46 = 6466 := rfl
private theorem seg46 : prun sourceTable 6466 c46 = some c47 := by
  simpa only [cost46] using runActions_sound acts46 c46 c47 checked46
private theorem reach47 : prun sourceTable 119675 c0 = some c47 := join_eq reach46 seg46 (by decide)

theorem reached : prun sourceTable 119675 ⟨0,0,0⟩ = some c47 := reach47

private theorem reached_unpacked : ∃ z, run0 sourceTable 119675 ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (5,true) := by
  have H := (enc_run sourceTable 119675 ⟨0,[],[]⟩).trans reached
  cases h : run0 sourceTable 119675 ⟨0,[],[]⟩ with
  | none => simp [h] at H
  | some z =>
    have he : enc z = c47 := Option.some.inj (by simpa [h] using H)
    have hq : z.q = 5 := congrArg PZ.q he
    have hl : pack z.l = 1 := congrArg PZ.l he
    have hb : z.l.headD false = true := by rw [← pack_head_eq,hl]; rfl
    exact ⟨z,rfl,by rw [hq,hb]⟩

private theorem rest (s : Slot) (hs : s ≠ (5,true)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩

theorem halter_exact (m : Machine) (hm : compatible sourceTable m) (k : Nat) (hk : HaltsAfter m k) : k = 119675 := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.halter_exact sourceTable 119675 z h (by rw [hs]; exact rest) m hm k hk

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 120000 m := by
  obtain ⟨z,h,hs⟩ := reached_unpacked
  exact BB6.Agent7Run0LastHole.bound sourceTable 119675 120000 z h (by decide) (by rw [hs]; exact rest) (by decide) m hm

#print axioms halter_exact
#print axioms safe
end BB6Generated.Raw133E0RE0LFFinite
