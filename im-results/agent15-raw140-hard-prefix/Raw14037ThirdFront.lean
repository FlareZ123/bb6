import Raw14037SecondReturn
import Raw14037G55Bridge
import Raw14037B2222Counter
import Raw14037B2222ExitBridge

namespace Raw14037ThirdFront
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
set_option maxRecDepth 500000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

def g55 : Prim := Raw14037Counter.G 4672 (U 3 13781 ++ [S 2]) [S 5,S 5]
def b2222 : Prim := boundary 4 false (U 5 17198) (U 1 3815 ++ [S 5,S 2,S 2,S 2,S 2])
def depleted : Prim := boundary 4 false [] (U 1 12414 ++ S 5::(U 2 8604 ++ Raw14042Counter.T 1432 ++ Raw14042Counter.cword .c315))
def d62 : Prim := boundary 3 false (U 6 39689 ++ [S 4]) (U 4 7040 ++ tailWord .s62)

theorem second_to_g55 :
    Reach M37 (Raw14037ReturnFront.section2 1952 5714) g55 := by
  have h0 := Raw14037ReturnFront.clean_half 1952 5708
  have h1 : Reach M37 (Raw14037ReturnFront.section3 1960 5708)
      (Raw14037SixBank.F 951 1 15338 .t542 [S 2]) :=
    Raw14037ReturnFront.even_transfer 1960 5707 3833 951 (by decide) (by decide)
  have h2 : Reach base (Raw14037SixBank.F 951 1 15338 .t542 [S 2])
      (Raw14037SixBank.F 1 4663 13784 .t1121 [S 2]) :=
    Raw14037SixBank.drainN 518 951 1 15338 .t542 [S 2] (by decide) (by decide)
  have h3 : Reach base (Raw14037SixBank.F 1 4663 13784 .t1121 [S 2]) g55 :=
    Raw14037GTerm.terminal_sound true .t1121 4663 13784 [S 2] (by decide)
  exact Reach.trans h0 (Reach.trans h1 (Reach.ext (fill_extends _ _) (Reach.trans h2 h3)))

theorem g55_to_b2222 : Reach M37 g55 b2222 := by
  have h0 : Reach base g55 (Raw14037BRight.B 18470 777 .s6405) :=
    Raw14037G55Bridge.return55 4671 13780 777 .s6421 (by decide)
  have h1 := Raw14037BRight.start .v37 18469 775 .s6405
  have h2 : Reach base (Raw14037BRight.K 7 18469 775 .s62542 [])
      (Raw14037BRight.K 3814 17200 0 .s6221 []) :=
    Raw14037BRight.iterate 423 7 775 18469 .s62542 [] (by decide) (by decide)
  have h3 : Reach base (Raw14037BRight.K 3814 17200 0 .s6221 []) b2222 := by
    exact ⟨_,Raw14037BLow.route6221 3814 (U 5 17198)⟩
  exact Reach.trans (Reach.ext (fill_extends _ _) h0) (Reach.trans h1 (Reach.ext (fill_extends _ _) (Reach.trans h2 h3)))

theorem b2222_to_depleted : Reach base b2222 depleted := by
  have h0 : Reach base b2222 (Raw14037B2222Counter.C 3820 8594 8 0 .c31 []) :=
    Raw14037B2222Counter.seedCounter 3815 (U 5 17188)
  have h1 := Raw14037B2222Counter.iterate 3820 8594 8 0 .c31 []
  have ht : Raw14042Counter.turn 8594 .c31 = (1432,.c315) := by decide
  rw [ht] at h1
  exact Reach.trans h0 h1

theorem depleted_to_d62 : Reach M37 depleted d62 := by
  have h0 : Reach M37 depleted
      (Raw14037DPhase.H 2 1431 .c315 (U 6 42038 ++ [S 4])) :=
    Raw14037B2222ExitBridge.toH 6206 4301 1431 .c315
  have h1 : Reach base (Raw14037DPhase.H 2 1431 .c315 (U 6 42038 ++ [S 4]))
      (Raw14037DPhase.H 7022 1 .c315 (U 6 39698 ++ [S 4])) :=
    Raw14037DPhase.iterate 780 2 1431 42038 .c315 [S 4] (by decide) (by decide) (by decide)
  have h2 : Reach base (Raw14037DPhase.H 7022 1 .c315 (U 6 39698 ++ [S 4])) d62 :=
    Raw14037DRoutes.route_sound true .c315 7021 39698 [S 4] (by decide)
  exact Reach.trans h0 (Reach.ext (fill_extends _ _) (Reach.trans h1 h2))

theorem d62_to_bRight : Reach base d62 (Raw14037BRight.B 93460 6614 .s62542) := by
  have h0 := dIter 39689 [S 4] (List.replicate 7040 false) .s62
  have h0' : Reach base d62
      (boundary 3 false [S 4] (U 4 46729 ++ word (trips 6614) ++ tailWord .s62542)) := by
    have ht : turn 39689 .s62 = (6614,.s62542) := by decide
    rw [ht] at h0
    simp only [word_append,word_four,List.append_assoc,merge] at h0
    exact h0
  have h1 := dEndE 46728 (word (trips 6614) ++ tailWord .s62542)
  have h2 := eEven 23364 1 (word (trips 6614) ++ tailWord .s62542)
  exact Reach.trans h0' (Reach.trans h1 h2)

theorem bRight_to_third :
    Reach M37 (Raw14037BRight.B 93460 6614 .s62542) (Raw14037ReturnFront.section2 32477 82631) := by
  have h0 : Reach M37 (Raw14037BRight.B 93460 6614 .s62542)
      (Raw14037BRight.K 7 93459 6613 .s62 []) :=
    Raw14037BRight.start .v37 93459 6612 .s62542
  have h1 : Reach base (Raw14037BRight.K 7 93459 6613 .s62 [])
      (Raw14037BRight.K 32470 82638 0 .s64 []) :=
    Raw14037BRight.iterate 3607 7 6613 93459 .s62 [] (by decide) (by decide)
  have h2 : Reach base (Raw14037BRight.K 32470 82638 0 .s64 [])
      (boundary 4 false (U 5 82635) (U 1 32474 ++ [S 5,S 4,S 2])) :=
    ⟨_,Raw14037BLow.route64 32470 (U 5 82635)⟩
  have h3 : Reach base (boundary 4 false (U 5 82635) (U 1 32474 ++ [S 5,S 4,S 2]))
      (boundary 4 false (U 5 82632) (U 1 32477 ++ [S 5,S 2,S 1,S 5])) :=
    ⟨_,Raw14037Section42.normalize 32474 (U 5 82632)⟩
  have h4 : Reach base (boundary 4 false (U 5 82632) (U 1 32477 ++ [S 5,S 2,S 1,S 5]))
      (Raw14037ReturnFront.section2 32477 82631) :=
    ⟨_,Raw14037SectionTail.finish 32477 (U 5 82631) [S 1,S 5]⟩
  exact Reach.trans h0 (Reach.ext (fill_extends _ _) (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 h4))))

theorem blank_to_d62 : Reach M37 primBlank d62 :=
  Reach.trans Raw14037SecondReturn.blank_to_second (Reach.trans second_to_g55
    (Reach.trans g55_to_b2222 (Reach.trans (Reach.ext (fill_extends _ _) b2222_to_depleted) depleted_to_d62)))

theorem blank_to_d62_ext (M : Table) (ext : Raw14037HardPrefix.Extends37 M) :
    Reach M primBlank d62 := by
  obtain ⟨t,h⟩ := blank_to_d62
  exact ⟨t,Raw14037HardPrefix.run_ext37 M ext t _ _ h⟩

theorem d62_to_third :
    Reach M37 d62 (Raw14037ReturnFront.section2 32477 82631) := by
  exact Reach.trans (Reach.ext (fill_extends _ _) d62_to_bRight) bRight_to_third

theorem blank_to_third : Reach M37 primBlank (Raw14037ReturnFront.section2 32477 82631) := by
  exact Reach.trans blank_to_d62 d62_to_third

theorem blank_to_third_ext (M : Table) (ext : Raw14037HardPrefix.Extends37 M) :
    Reach M primBlank (Raw14037ReturnFront.section2 32477 82631) := by
  obtain ⟨t,h⟩ := blank_to_third
  exact ⟨t,Raw14037HardPrefix.run_ext37 M ext t _ _ h⟩

#print axioms d62_to_third
#print axioms blank_to_third
#print axioms blank_to_third_ext
#print axioms d62_to_bRight
#print axioms bRight_to_third
#print axioms second_to_g55
#print axioms g55_to_b2222
#print axioms b2222_to_depleted
#print axioms depleted_to_d62
#print axioms blank_to_d62
#print axioms blank_to_d62_ext
end Raw14037ThirdFront
