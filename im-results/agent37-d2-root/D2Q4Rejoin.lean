import ExceptionalBGeneral
import PacketSource
import BoundaryBZero
import AP2PacketBoundarySource
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2Q4

open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent31PacketSource

private def fixedTail : List Bool := false :: List.replicate 6 true

private theorem obs_refl (c : Cfg) : ObsEq c c := by
  change BB6.Padding.CfgEq (represent c) (represent c)
  exact ⟨BB6.Padding.tapeEq_refl _, rfl, BB6.Padding.tapeEq_refl _, rfl⟩

private theorem start_eq (m : Nat) :
    DRegularSource.sourceSection ⟨27*m+7,4,1⟩ =
      init (List.replicate (3*(9*m+1)+2) true ++
        false :: (pairs 3 ++ [true,true])) := by
  have hn : 27*m+7-2 = 3*(9*m+1)+2 := by omega
  simp [DRegularSource.sourceSection, hn, oppairs, pairs, init, List.append_assoc]

private theorem packet1_eq (m : Nat) :
    BB6.Agent32EAll.output (9*m+1) 3 [] =
      packet (3*(24*m+3)+4) 0 8 fixedTail := by
  have h : 8*(9*m+1)+5 = 3*(24*m+3)+4 := by omega
  simp [BB6.Agent32EAll.output, packet, word, fixedTail, oppairs, h]

private theorem first_E (m : Nat) :
    ObsEq
      (run (BB6.Agent32EAll.duration (9*m+1) 3)
        (DRegularSource.sourceSection ⟨27*m+7,4,1⟩))
      (packet (3*(24*m+3)+4) 0 8 fixedTail) := by
  rw [start_eq, ← packet1_eq]
  exact BB6.Agent32EAll.all_e_double_implicit_blank (9*m+1) 3

private def secondTime (m : Nat) : Nat :=
  12*(24*m+3)*(24*m+3)+49*(24*m+3)+58

private theorem second_E (m : Nat) :
    run (secondTime m) (packet (3*(24*m+3)+4) 0 8 fixedTail) =
      packet (3*(64*m+10)+3) 2 5 fixedTail := by
  have h : 8*(24*m+3)+9 = 3*(64*m+10)+3 := by omega
  simpa only [secondTime, Nat.mul_zero, Nat.add_zero, h] using
    e_packet (24*m+3) 0 5 fixedTail

private theorem regular_eq_source (a q b : Nat) (ha : 2 ≤ a) :
    BB6.Agent2BoundaryBZero.regularSection a q b =
      DRegularSource.sourceSection ⟨a,q,b⟩ := by
  have hs : List.replicate a true =
      List.replicate 2 true ++ List.replicate (a-2) true := by
    rw [List.replicate_append_replicate]
    congr 1
    omega
  unfold BB6.Agent2BoundaryBZero.regularSection DRegularSource.sourceSection init
  rw [hs]
  simp [List.replicate, List.append_assoc]

private theorem final_A (m : Nat) :
    run (BB6.Agent2AP2PacketBoundary.sourceTime (64*m+10) 2 1)
        (packet (3*(64*m+10)+3) 2 5 fixedTail) =
      DRegularSource.sourceSection ⟨512*m+103,3,2⟩ := by
  have he : BB6.Agent2AP2PacketBoundary.endpoint (64*m+10) 2 1 =
      BB6.Agent2BoundaryBZero.regularSection (512*m+103) 3 2 := by
    have hi : CryptidA.wordInc (BB6.Agent2AP2PacketBoundary.words 2 1) = 6 := by decide
    unfold BB6.Agent2AP2PacketBoundary.endpoint
    dsimp only
    rw [hi]
    have ha : 2*(4*(64*m+10)+3+6)+5 = 512*m+103 := by omega
    rw [ha]
    simp only [BB6.Agent2BoundaryBZero.regularSection, List.append_assoc]
  have hin : packet (3*(64*m+10)+3) 2 5 fixedTail =
      BB6.Agent2AP2PacketBoundary.input (64*m+10) 2 1 := by
    simp only [packet, word, BB6.Agent2AP2PacketBoundary.input, fixedTail,
      BB6.Agent2AP2PacketBoundary.fixedTail, List.append_assoc]
  have hs := regular_eq_source (512*m+103) 3 2 (by omega)
  calc
    _ = run (BB6.Agent2AP2PacketBoundary.sourceTime (64*m+10) 2 1)
        (BB6.Agent2AP2PacketBoundary.input (64*m+10) 2 1) :=
      congrArg (run (BB6.Agent2AP2PacketBoundary.sourceTime (64*m+10) 2 1)) hin
    _ = BB6.Agent2AP2PacketBoundary.endpoint (64*m+10) 2 1 :=
      BB6.Agent2AP2PacketBoundary.a_p2_packet_reentry (64*m+10) 2 1
    _ = _ := he.trans hs

def q4Time (m : Nat) : Nat :=
  BB6.Agent32EAll.duration (9*m+1) 3 + secondTime m +
    BB6.Agent2AP2PacketBoundary.sourceTime (64*m+10) 2 1

/-- Every member of this q=4 cylinder returns to a canonical regular
    section by three original-machine macros, E then E then A. -/
theorem q4_rejoin (m : Nat) :
    ObsEq (run (q4Time m) (DRegularSource.sourceSection ⟨27*m+7,4,1⟩))
      (DRegularSource.sourceSection ⟨512*m+103,3,2⟩) := by
  have h2 : ObsEq
      (run (secondTime m) (packet (3*(24*m+3)+4) 0 8 fixedTail))
      (packet (3*(64*m+10)+3) 2 5 fixedTail) := by
    rw [second_E]
    exact obs_refl _
  have h3 : ObsEq
      (run (BB6.Agent2AP2PacketBoundary.sourceTime (64*m+10) 2 1)
        (packet (3*(64*m+10)+3) 2 5 fixedTail))
      (DRegularSource.sourceSection ⟨512*m+103,3,2⟩) := by
    rw [final_A]
    exact obs_refl _
  exact source_chain _ _ _ _ _
    (source_chain _ _ _ _ _ (first_E m) h2) h3

#print axioms q4_rejoin

end BB6.Agent37D2Q4
