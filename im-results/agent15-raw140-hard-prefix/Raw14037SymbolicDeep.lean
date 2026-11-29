import Raw14037HardPrefix
import Raw14037ATailBridge
import Raw14037DEntry
import Raw14037DRoutes
import Raw14037BRight
import Raw14037BLow
import Raw14037SectionTail

namespace Raw14037SymbolicDeep
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary

def deep : BState :=
  ⟨1,false,U 1 2 ++ U 3 134 ++ U 5 410,[S 2,S 1,S 5]⟩

/-- Exact primitive reachability through the first six-bank drain and terminal,
    replacing the corresponding concrete replay. -/
theorem transfer_to_aTail :
    Reach M37 Raw14037RootBridge.transferOut.prim
      (Raw14037Counter.G 15 (U 3 70 ++ [S 2]) [S 1,S 1,S 5,S 1,S 1]) := by
  have h0 : Reach base
      (Raw14037SixBank.F 3 1 74 .t5215 [S 2])
      (Raw14037SixBank.F 1 10 71 .t1155 [S 2]) :=
    ⟨826,Raw14037SixBank.advance 1 1 71 .t5215 [S 2]⟩
  have h1 := Raw14037Terminal.one 10 70 .t1155 [S 2]
  have h : Reach base Raw14037RootBridge.transferOut.prim
      (Raw14037Counter.G 15 (U 3 70 ++ [S 2]) [S 1,S 1,S 5,S 1,S 1]) :=
    Reach.trans h0 h1
  exact Reach.ext (fill_extends _ _) h

theorem aTail_to_dDrain :
    Reach M37
      (Raw14037Counter.G 15 (U 3 70 ++ [S 2]) [S 1,S 1,S 5,S 1,S 1])
      (Raw14037DPhase.H 2 10 .c32 (U 6 188 ++ [S 4])) := by
  have h0 := Reach.ext (M := M37) (fill_extends _ _) Raw14037ATailBridge.t11511_to_dPhaseEntry
  have h1 : Reach M37
      (boundary 3 false (U 5 186) (S 2::Raw14042Counter.T 11 ++ Raw14042Counter.cword .c32))
      (Raw14037DPhase.H 2 10 .c32 (U 6 188 ++ [S 4])) :=
    ⟨2279,Raw14037DEntry.normalize37 186 (Raw14042Counter.T 10 ++ Raw14042Counter.cword .c32)⟩
  exact Reach.trans h0 h1

/-- The second drain, low-tail route, arbitrary six-bank iteration and
    homogeneous even exit. All transitions here use the common partial table. -/
theorem dDrain_to_bRight :
    Reach base (Raw14037DPhase.H 2 10 .c32 (U 6 188 ++ [S 4]))
      (Raw14037BRight.B 456 27 .s6421) := by
  have h0 : Reach base (Raw14037DPhase.H 2 10 .c32 (U 6 188 ++ [S 4]))
      (Raw14037DPhase.H 47 1 .c31 (U 6 173 ++ [S 4])) :=
    Raw14037DPhase.iterate 5 2 10 188 .c32 [S 4] (by decide) (by decide) (by decide)
  have h1 : Reach base (Raw14037DPhase.H 47 1 .c31 (U 6 173 ++ [S 4]))
      (boundary 3 false (U 6 165 ++ [S 4]) (U 4 62 ++ tailWord .s62)) :=
    Raw14037DRoutes.route_sound true .c31 46 173 [S 4] (by decide)
  have h2 := dIter 165 [S 4] (List.replicate 62 false) .s62
  have h2' : Reach base
      (boundary 3 false (U 6 165 ++ [S 4]) (U 4 62 ++ tailWord .s62))
      (boundary 3 false [S 4] (U 4 227 ++ word (trips 27) ++ tailWord .s6421)) := by
    have ht : turn 165 .s62 = (27,.s6421) := by decide
    rw [ht] at h2
    simp only [word_append,word_four,List.append_assoc,merge] at h2
    exact h2
  have h3 := dEndE 226 (word (trips 27) ++ tailWord .s6421)
  have h4 := eEven 113 1 (word (trips 27) ++ tailWord .s6421)
  exact Reach.trans h0 (Reach.trans h1 (Reach.trans h2' (Reach.trans h3 h4)))

theorem bRight_to_deep :
    Reach M37 (Raw14037BRight.B 456 27 .s6421) deep.prim := by
  have h0 : Reach M37 (Raw14037BRight.B 456 27 .s6421)
      (Raw14037BRight.K 7 455 25 .s6405 []) :=
    Raw14037BRight.start .v37 455 25 .s6421
  have h1 : Reach base (Raw14037BRight.K 7 455 25 .s6405 [])
      (Raw14037BRight.K 124 416 1 .s62542 []) :=
    Raw14037BRight.iterate 13 7 25 455 .s6405 [] (by decide) (by decide)
  have h2 : Reach base (Raw14037BRight.K 124 416 1 .s62542 [])
      (boundary 4 false (U 5 411) (U 1 134 ++ [S 5,S 2,S 1,S 5])) :=
    ⟨14796,Raw14037BLow.route64462542 124 (U 5 411)⟩
  have h3 : Reach base
      (boundary 4 false (U 5 411) (U 1 134 ++ [S 5,S 2,S 1,S 5]))
      deep.prim :=
    ⟨2555,Raw14037SectionTail.finish 134 (U 5 410) [S 1,S 5]⟩
  exact Reach.trans h0 (Reach.ext (fill_extends _ _) (Reach.trans h1 (Reach.trans h2 h3)))

/-- Full authentic-root path to the deep clean section without a half-million
    macro-exit decision computation. -/
theorem transfer_to_deep :
    Reach M37 Raw14037RootBridge.transferOut.prim deep.prim :=
  Reach.trans transfer_to_aTail
    (Reach.trans aTail_to_dDrain
      (Reach.trans (Reach.ext (fill_extends _ _) dDrain_to_bRight) bRight_to_deep))

theorem blank_to_deep : Reach M37 primBlank deep.prim :=
  Reach.trans Raw14037HardPrefix.blank_to_transferOut transfer_to_deep

theorem blank_to_deep_ext (M : Table) (ext : Raw14037HardPrefix.Extends37 M) :
    Reach M primBlank deep.prim := by
  obtain ⟨t,h⟩ := blank_to_deep
  exact ⟨t,Raw14037HardPrefix.run_ext37 M ext t _ _ h⟩

#print axioms transfer_to_aTail
#print axioms aTail_to_dDrain
#print axioms dDrain_to_bRight
#print axioms bRight_to_deep
#print axioms transfer_to_deep
#print axioms blank_to_deep
#print axioms blank_to_deep_ext
end Raw14037SymbolicDeep
