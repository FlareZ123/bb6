import NineteenthTerminalCertificate
import BlankEighteenthRejoin
import DRegularSourceBlocked

set_option maxHeartbeats 100000000
set_option maxRecDepth 55000

namespace BB6.Agent2NineteenthRoot

open CryptidBoundary BB6.BoundaryPadding BB6.Padding

def exception19Time : Nat :=
  BB6.Agent2EighteenthRoot.reentry18Time +
    DRegular.accumulated 9780 seed19


/-- Lift the exact nineteenth regular segment to the authentic blank root.
    The source proof is deliberately chunked into 152 blocks of 64 sections
    and a 52-section tail, rather than a single 9,780-step transport induction. -/
theorem blank_nineteenth_exception :
    ObsEq (run exception19Time blank)
      (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩) := by
  have hmodel : DRegular.run (64*152+52) seed19 =
      some ⟨9*t19+10,9,1⟩ := by
    simpa only [show 64*152+52 = 9780 by decide] using
      terminal9780_exact
  have hsegment := BB6.Agent37DRegularSourceBlocked.source_transport_blocked 64 152 52
    seed19 ⟨9*t19+10,9,1⟩ seed19_canon hmodel
  have hsegment' :
      ObsEq
        (CryptidBoundary.run (DRegular.accumulated 9780 seed19)
          (DRegularSource.sourceSection seed19))
        (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩) := by
    simpa only [show 9780 = 64*152+52 by decide] using hsegment
  simpa only [exception19Time] using
    (source_chain
      BB6.Agent2EighteenthRoot.reentry18Time
      (DRegular.accumulated 9780 seed19)
      blank
      (DRegularSource.sourceSection seed19)
      (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩)
      BB6.Agent2EighteenthRoot.blank_eighteenth_reentry
      hsegment')

#print axioms blank_nineteenth_exception

end BB6.Agent2NineteenthRoot
