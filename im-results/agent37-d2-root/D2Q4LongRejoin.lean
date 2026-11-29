import D2Q4Rejoin

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2Q4Long

open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent31PacketSource

private def tail : List Bool := false :: List.replicate 6 true

private theorem exact_obs {c d : Cfg} (h : c = d) : ObsEq c d := by
  subst d
  exact ⟨BB6.Padding.tapeEq_refl _, rfl, BB6.Padding.tapeEq_refl _, rfl⟩

private def k1 (m : Nat) := 81*m+4
private def k2 (m : Nat) := 216*m+11
private def k3 (m : Nat) := 576*m+31
private def kB (m : Nat) := 1536*m+85
private def kA (m : Nat) := 4096*m+229

private def p1 (m : Nat) := packet (3*k2 m+4) 0 8 tail
private def p2 (m : Nat) := packet (3*k3 m+4) 2 5 tail
private def p3 (m : Nat) := packet (3*kB m+2) 4 2 tail
private def p4 (m : Nat) := packet (3*kA m+3) 3 2 tail

private def t1 (m : Nat) := BB6.Agent32EAll.duration (k1 m) 3
private def t2 (m : Nat) := 12*k2 m*k2 m+49*k2 m+58
private def t3 (m : Nat) := 12*k3 m*k3 m+49*k3 m+58+12
private def tB (m : Nat) := 12*kB m*kB m+49*kB m+40
private def tA (m : Nat) := BB6.Agent2AP2PacketBoundary.sourceTime (kA m) 3 0

private theorem first_E (m : Nat) :
    ObsEq (run (t1 m) (DRegularSource.sourceSection ⟨243*m+16,4,1⟩)) (p1 m) := by
  have hn : 243*m+16-2 = 3*k1 m+2 := by unfold k1; omega
  have hs : DRegularSource.sourceSection ⟨243*m+16,4,1⟩ =
      init (List.replicate (3*k1 m+2) true ++ false :: (pairs 3 ++ [true,true])) := by
    simp [DRegularSource.sourceSection, hn, oppairs, pairs, init, List.append_assoc]
  have ha : 8*k1 m+5 = 3*k2 m+4 := by unfold k1 k2; omega
  have hp : BB6.Agent32EAll.output (k1 m) 3 [] = p1 m := by
    simp [BB6.Agent32EAll.output, p1, packet, word, tail, oppairs, ha]
  rw [t1, hs, ← hp]
  exact BB6.Agent32EAll.all_e_double_implicit_blank (k1 m) 3

private theorem second_E (m : Nat) : run (t2 m) (p1 m) = p2 m := by
  have h : 8*k2 m+9 = 3*k3 m+4 := by unfold k2 k3; omega
  simpa only [t2, p1, p2, Nat.mul_zero, Nat.add_zero, h] using
    e_packet (k2 m) 0 5 tail

private theorem third_E (m : Nat) : run (t3 m) (p2 m) = p3 m := by
  have h : 8*k3 m+9 = 3*kB m+2 := by unfold k3 kB; omega
  simpa only [t3, p2, p3, h] using e_packet (k3 m) 2 2 tail

private theorem fourth_B (m : Nat) : run (tB m) (p3 m) = p4 m := by
  have h : 8*kB m+10 = 3*kA m+3 := by unfold kB kA; omega
  simpa only [tB, p3, p4, h] using b_packet (kB m) 3 2 tail

private theorem final_A (m : Nat) :
    run (tA m) (p4 m) = DRegularSource.sourceSection ⟨32768*m+1849,3,2⟩ := by
  have hi : CryptidA.wordInc (BB6.Agent2AP2PacketBoundary.words 3 0) = 3 := by decide
  have he : BB6.Agent2AP2PacketBoundary.endpoint (kA m) 3 0 =
      DRegularSource.sourceSection ⟨32768*m+1849,3,2⟩ := by
    have ha : 2*(4*kA m+3+3)+5 = 32768*m+1849 := by unfold kA; omega
    have hs : List.replicate (32768*m+1849) true =
        List.replicate 2 true ++ List.replicate (32768*m+1849-2) true := by
      rw [List.replicate_append_replicate]
      congr 1
      omega
    unfold BB6.Agent2AP2PacketBoundary.endpoint
    dsimp only
    rw [hi, ha, hs]
    simp [DRegularSource.sourceSection, init, List.append_assoc, List.replicate]
  have hin : p4 m = BB6.Agent2AP2PacketBoundary.input (kA m) 3 0 := by
    simp only [p4, packet, word, BB6.Agent2AP2PacketBoundary.input, tail,
      BB6.Agent2AP2PacketBoundary.fixedTail, List.append_assoc]
  calc
    _ = run (tA m) (BB6.Agent2AP2PacketBoundary.input (kA m) 3 0) :=
      congrArg (run (tA m)) hin
    _ = BB6.Agent2AP2PacketBoundary.endpoint (kA m) 3 0 :=
      BB6.Agent2AP2PacketBoundary.a_p2_packet_reentry (kA m) 3 0
    _ = _ := he

def longTime (m : Nat) := t1 m + t2 m + t3 m + tB m + tA m

/-- A whole residue cylinder of q=4 exceptions returns to regular
    suffix (01)^3 11 via E,E,E,B,A. -/
theorem long_rejoin (m : Nat) :
    ObsEq (run (longTime m) (DRegularSource.sourceSection ⟨243*m+16,4,1⟩))
      (DRegularSource.sourceSection ⟨32768*m+1849,3,2⟩) := by
  exact source_chain _ _ _ _ _
    (source_chain _ _ _ _ _
      (source_chain _ _ _ _ _
        (source_chain _ _ _ _ _ (first_E m) (exact_obs (second_E m)))
        (exact_obs (third_E m)))
      (exact_obs (fourth_B m)))
    (exact_obs (final_A m))

#print axioms long_rejoin
end BB6.Agent37D2Q4Long
