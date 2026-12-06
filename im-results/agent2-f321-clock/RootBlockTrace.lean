import BlockTrace
import AnchorEpoch
import SourceHaltingBridge

namespace BB6.Agent2F321RootClock

open BB6.Agent31F321Density
open BB6.Agent2F321AnchorEpoch
open BB6.Agent2F321BlockTrace
open BB6.Agent2F321Clock

/-- Every genuine root-to-gate path has a last small-second anchor, and its
    complete H/F suffix from that anchor admits an exact weighted block
    trace.  This joins the root anchor decomposition to the primitive clock. -/
theorem terminal_has_last_anchor_blockTrace {n D : Nat}
    (h : CounterReach 1 1 (n+1) (D+1) D) :
    ∃ q R c m t,
      AnchorChain q 6 1 R c ∧
      (c=1 ∨ c=2) ∧
      HFBlockTrace m t R c (D+1) D ∧
      Trace R c t (D+1) D := by
  obtain ⟨q,R,c,m,hchain,hhf,hc⟩ := terminal_has_last_anchor_HF h
  obtain ⟨t,hblocks⟩ := HFRun.toBlockTrace hhf
  exact ⟨q,R,c,m,t,hchain,hc,hblocks,hblocks.toTrace⟩

#print axioms terminal_has_last_anchor_blockTrace

end BB6.Agent2F321RootClock
