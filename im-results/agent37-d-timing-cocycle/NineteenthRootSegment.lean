import NineteenthTerminalCertificate
import DRegularSourceBlocked

set_option maxHeartbeats 100000000
set_option maxRecDepth 55000

namespace BB6.Agent2NineteenthRoot

open CryptidBoundary BB6.BoundaryPadding BB6.Padding

/-- Original-source lift of the exact nineteenth regular-model segment.
    The generic blockwise transport lemma keeps the physical-source induction
    bounded at 64 sections while the model endpoint remains kernel-certified. -/
theorem blank_nineteenth_segment :
    ObsEq
      (CryptidBoundary.run (DRegular.accumulated 9780 seed19)
        (DRegularSource.sourceSection seed19))
      (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩) := by
  have hmodel : DRegular.run (64*152+52) seed19 =
      some ⟨9*t19+10,9,1⟩ := by
    simpa only [show 64*152+52 = 9780 by decide] using
      terminal9780_exact
  have hsegment := BB6.Agent37DRegularSourceBlocked.source_transport_blocked
    64 152 52 seed19 ⟨9*t19+10,9,1⟩ seed19_canon hmodel
  simpa only [show 9780 = 64*152+52 by decide] using hsegment

end BB6.Agent2NineteenthRoot
