import Raw14037SymbolicDeep
import Raw14037ReturnFront
import Raw14037Section42

namespace Raw14037SecondReturn
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

theorem deep_to_transfer :
    Reach M37 Raw14037SymbolicDeep.deep.prim
      (Raw14037SixBank.F 67 1 1094 .t542 [S 2]) := by
  have h0 : Reach M37 Raw14037SymbolicDeep.deep.prim
      (Raw14037ReturnFront.section3 142 404) :=
    Raw14037ReturnFront.clean_half 134 404
  have h1 : Reach M37 (Raw14037ReturnFront.section3 142 404)
      (Raw14037SixBank.F 67 1 1094 .t542 [S 2]) :=
    Raw14037ReturnFront.even_transfer 142 403 272 67 (by decide) (by decide)
  exact Reach.trans h0 h1

theorem transfer_to_c31 :
    Reach base (Raw14037SixBank.F 67 1 1094 .t542 [S 2])
      (Raw14037Counter.G 343 (U 3 977 ++ [S 2]) [S 3,S 1]) := by
  have h0 : Reach base (Raw14037SixBank.F 67 1 1094 .t542 [S 2])
      (Raw14037SixBank.F 1 325 986 .t542 [S 2]) :=
    Raw14037SixBank.drainN 36 67 1 1094 .t542 [S 2] (by decide) (by decide)
  have h1 : Reach base (Raw14037SixBank.F 1 325 986 .t542 [S 2])
      (Raw14037Counter.G 343 (U 3 977 ++ [S 2]) [S 3,S 1]) :=
    Raw14037GTerm.terminal_sound true .t542 325 986 [S 2] (by decide)
  exact Reach.trans h0 h1

theorem c31_to_dDrain :
    Reach M37 (Raw14037Counter.G 343 (U 3 977 ++ [S 2]) [S 3,S 1])
      (Raw14037DPhase.H 2 162 .c32 (U 6 2648 ++ [S 4])) := by
  have h0 : Reach base (Raw14037Counter.G 343 (U 3 977 ++ [S 2]) [S 3,S 1])
      (Raw14037Counter.G 1320 [S 2] (Raw14042Counter.T 162 ++ Raw14042Counter.cword .c35221)) :=
    Raw14037Counter.iterate 977 343 0 .c31 [S 2]
  have h1 : Reach base
      (Raw14037Counter.G 1320 [S 2] (Raw14042Counter.T 162 ++ Raw14042Counter.cword .c35221))
      (boundary 1 false [] (U 2 1324 ++ Raw14042Counter.T 163 ++ Raw14042Counter.cword .c32)) :=
    Raw14037Counter.deplete 1320 162 .c35221
  let R := Raw14042Counter.T 163 ++ Raw14042Counter.cword .c32
  have h2 : Reach base (boundary 1 false [] (U 2 1324 ++ R))
      (boundary 3 false (U 5 2646) (S 2::R)) :=
    ⟨_,Raw14037TwoBank.evenBank 661 R⟩
  have h3 : Reach M37 (boundary 3 false (U 5 2646) (S 2::R))
      (Raw14037DPhase.H 2 162 .c32 (U 6 2648 ++ [S 4])) :=
    ⟨_,Raw14037DEntry.normalize37 2646 (Raw14042Counter.T 162 ++ Raw14042Counter.cword .c32)⟩
  exact Reach.trans (Reach.ext (fill_extends _ _) (Reach.trans h0 (Reach.trans h1 h2))) h3

theorem dDrain_to_bRight :
    Reach base (Raw14037DPhase.H 2 162 .c32 (U 6 2648 ++ [S 4]))
      (Raw14037BRight.B 6368 396 .s6405) := by
  have h0 : Reach base (Raw14037DPhase.H 2 162 .c32 (U 6 2648 ++ [S 4]))
      (Raw14037DPhase.H 794 0 .c35221 (U 6 2384 ++ [S 4])) :=
    Raw14037DPhase.iterate 88 2 162 2648 .c32 [S 4] (by decide) (by decide) (by decide)
  have h1 : Reach base (Raw14037DPhase.H 794 0 .c35221 (U 6 2384 ++ [S 4]))
      (boundary 3 false (U 6 2380 ++ [S 4]) (U 4 803 ++ tailWord .s62)) :=
    Raw14037DRoutes.route_sound false .c35221 793 2384 [S 4] (by decide)
  have h2 := dIter 2380 [S 4] (List.replicate 803 false) .s62
  have h2' : Reach base
      (boundary 3 false (U 6 2380 ++ [S 4]) (U 4 803 ++ tailWord .s62))
      (boundary 3 false [S 4] (U 4 3183 ++ word (trips 396) ++ tailWord .s6405)) := by
    have ht : turn 2380 .s62 = (396,.s6405) := by decide
    rw [ht] at h2
    simp only [word_append,word_four,List.append_assoc,merge] at h2
    exact h2
  have h3 := dEndE 3182 (word (trips 396) ++ tailWord .s6405)
  have h4 := eEven 1591 1 (word (trips 396) ++ tailWord .s6405)
  exact Reach.trans h0 (Reach.trans h1 (Reach.trans h2' (Reach.trans h3 h4)))

theorem bRight_to_second :
    Reach M37 (Raw14037BRight.B 6368 396 .s6405) (Raw14037ReturnFront.section2 1952 5714) := by
  have h0 : Reach M37 (Raw14037BRight.B 6368 396 .s6405)
      (Raw14037BRight.K 7 6367 394 .s62542 []) :=
    Raw14037BRight.start .v37 6367 394 .s6405
  have h1 : Reach base (Raw14037BRight.K 7 6367 394 .s62542 [])
      (Raw14037BRight.K 1942 5722 0 .s6405 []) :=
    Raw14037BRight.iterate 215 7 394 6367 .s62542 [] (by decide) (by decide)
  have h2 : Reach base (Raw14037BRight.K 1942 5722 0 .s6405 [])
      (boundary 4 false (U 5 5718) (U 1 1949 ++ [S 5,S 4,S 2])) :=
    ⟨177157,Raw14037BLow.route6405 1942 (U 5 5718)⟩
  have h42 : Reach base
      (boundary 4 false (U 5 5718) (U 1 1949 ++ [S 5,S 4,S 2]))
      (boundary 4 false (U 5 5715) (U 1 1952 ++ [S 5,S 2,S 1,S 5])) :=
    ⟨128855,Raw14037Section42.normalize 1949 (U 5 5715)⟩
  have h3 : Reach base
      (boundary 4 false (U 5 5715) (U 1 1952 ++ [S 5,S 2,S 1,S 5]))
      (Raw14037ReturnFront.section2 1952 5714) :=
    ⟨19*1952+9,Raw14037SectionTail.finish 1952 (U 5 5714) [S 1,S 5]⟩
  exact Reach.trans h0 (Reach.ext (fill_extends _ _) (Reach.trans h1 (Reach.trans h2 (Reach.trans h42 h3))))

theorem deep_to_second :
    Reach M37 Raw14037SymbolicDeep.deep.prim (Raw14037ReturnFront.section2 1952 5714) :=
  Reach.trans deep_to_transfer
    (Reach.trans (Reach.ext (fill_extends _ _) transfer_to_c31)
      (Reach.trans c31_to_dDrain
        (Reach.trans (Reach.ext (fill_extends _ _) dDrain_to_bRight) bRight_to_second)))

theorem blank_to_second :
    Reach M37 primBlank (Raw14037ReturnFront.section2 1952 5714) :=
  Reach.trans Raw14037SymbolicDeep.blank_to_deep deep_to_second

theorem blank_to_second_ext (M : Table) (ext : Raw14037HardPrefix.Extends37 M) :
    Reach M primBlank (Raw14037ReturnFront.section2 1952 5714) := by
  obtain ⟨t,h⟩ := blank_to_second
  exact ⟨t,Raw14037HardPrefix.run_ext37 M ext t _ _ h⟩

#print axioms deep_to_transfer
#print axioms transfer_to_c31
#print axioms c31_to_dDrain
#print axioms dDrain_to_bRight
#print axioms bRight_to_second
#print axioms deep_to_second
#print axioms blank_to_second
#print axioms blank_to_second_ext
end Raw14037SecondReturn
