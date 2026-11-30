import BoundaryBZero
import EFirstAPacket
import AP2PacketBoundarySource
import AOnePacketBoundarySource

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2EARejoin
open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent31PacketSource

private theorem exact_obs {c d : Cfg} (h : c = d) : ObsEq c d := by
  subst d
  exact ⟨BB6.Padding.tapeEq_refl _, rfl, BB6.Padding.tapeEq_refl _, rfl⟩

private theorem regular_eq (a q b : Nat) (ha : 2 ≤ a) :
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

def cost4 (t : Nat) :=
  BB6.Agent2EFirstAPacket.duration t 4 +
    BB6.Agent2AP2PacketBoundary.sourceTime (8*t+6) 0 2

def cost8 (t : Nat) :=
  BB6.Agent2EFirstAPacket.duration t 8 +
    BB6.Agent2AOneBoundary.aCost (8*t+6) 0 5

/-- Specialize existing universal E/A source boundaries to the fifth
    D2 exit, retaining the exact endpoint and primitive time. -/
theorem close4 (t : Nat) :
    ObsEq (run (cost4 t) (DRegularSource.sourceSection ⟨9*t+10,4,1⟩))
      (DRegularSource.sourceSection ⟨64*t+75,3,2⟩) := by
  have hE := BB6.Agent2EFirstAPacket.exceptional_EA_packet t 4 (by decide)
  have hidx : 24*t+21 = 3*(8*t+6)+3 := by omega
  have hinput : BB6.Agent2EFirstAPacket.packetOutput t 4 =
      BB6.Agent2AP2PacketBoundary.input (8*t+6) 0 2 := by
    simp [BB6.Agent2EFirstAPacket.packetOutput,
      BB6.Agent2EFirstAPacket.fixedTail, BB6.Agent2AP2PacketBoundary.input,
      BB6.Agent2AP2PacketBoundary.fixedTail, packet, word, hidx]
  have hi : CryptidA.wordInc (BB6.Agent2AP2PacketBoundary.words 0 2) = 8 := by decide
  have he : BB6.Agent2AP2PacketBoundary.endpoint (8*t+6) 0 2 =
      BB6.Agent2BoundaryBZero.regularSection (64*t+75) 3 2 := by
    have ha : 2*(4*(8*t+6)+3+8)+5 = 64*t+75 := by omega
    unfold BB6.Agent2AP2PacketBoundary.endpoint
    dsimp only
    rw [hi,ha]
    simp only [BB6.Agent2BoundaryBZero.regularSection,List.append_assoc]
  have hA : ObsEq
      (run (BB6.Agent2AP2PacketBoundary.sourceTime (8*t+6) 0 2)
        (BB6.Agent2EFirstAPacket.packetOutput t 4))
      (DRegularSource.sourceSection ⟨64*t+75,3,2⟩) := by
    apply exact_obs
    calc
      _ = run (BB6.Agent2AP2PacketBoundary.sourceTime (8*t+6) 0 2)
          (BB6.Agent2AP2PacketBoundary.input (8*t+6) 0 2) :=
        congrArg (run (BB6.Agent2AP2PacketBoundary.sourceTime (8*t+6) 0 2)) hinput
      _ = _ := (BB6.Agent2AP2PacketBoundary.a_p2_packet_reentry (8*t+6) 0 2).trans
        (he.trans (regular_eq _ _ _ (by omega)))
  exact source_chain _ _ _ _ _ hE hA

/-- The sixth exit has q=8, so the existing A p=1 boundary closes
    its sixteen-one packet to a pure unary section. -/
theorem close8 (t : Nat) :
    ObsEq (run (cost8 t) (DRegularSource.sourceSection ⟨9*t+10,8,1⟩))
      (DRegularSource.sourceSection ⟨64*t+117,0,0⟩) := by
  have hE := BB6.Agent2EFirstAPacket.exceptional_EA_packet t 8 (by decide)
  have hidx : 24*t+21 = 3*(8*t+6)+3 := by omega
  have hinput : BB6.Agent2EFirstAPacket.packetOutput t 8 =
      packet (3*(8*t+6)+3) 0 (3*5+1) (false::List.replicate 6 true) := by
    simp [BB6.Agent2EFirstAPacket.packetOutput,BB6.Agent2EFirstAPacket.fixedTail,hidx]
  have hi : CryptidA.wordInc (BB6.Agent2AOneBoundary.aWords 0 5) = 29 := by decide
  have ha : BB6.Agent2AOneBoundary.aUnary (8*t+6) 0 5 = 64*t+117 := by
    unfold BB6.Agent2AOneBoundary.aUnary
    rw [hi]
    omega
  have hA0 := BB6.Agent2AOneBoundary.a_p1_boundary (8*t+6) 0 5
  rw [← hinput,ha] at hA0
  have he : (⟨[],false,List.replicate (64*t+117) true,5⟩ : Cfg) =
      BB6.Agent2BoundaryBZero.regularSection (64*t+117) 0 0 := by
    simp [BB6.Agent2BoundaryBZero.regularSection,oppairs]
  rw [he,regular_eq _ _ _ (by omega)] at hA0
  exact source_chain _ _ _ _ _ hE hA0

#print axioms close4
#print axioms close8
end BB6.Agent37D2EARejoin
