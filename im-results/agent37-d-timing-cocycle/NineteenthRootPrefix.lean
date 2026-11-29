import BlankEighteenthRejoin
import NineteenthRootSegment

set_option maxHeartbeats 100000000
set_option maxRecDepth 55000

namespace BB6.Agent2NineteenthRoot

open CryptidBoundary BB6.BoundaryPadding BB6.Padding

def exception19Time : Nat :=
  BB6.Agent2EighteenthRoot.reentry18Time +
    DRegular.accumulated 9780 seed19

/-- Authentic blank-root nineteenth exception, composed from the already
    audited eighteenth reentry and the independently checked 9,780-section
    original-source segment. -/
theorem blank_nineteenth_exception :
    ObsEq (run exception19Time blank)
      (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩) := by
  change ObsEq
    (run (BB6.Agent2EighteenthRoot.reentry18Time +
      DRegular.accumulated 9780 seed19) blank)
    (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩)
  exact source_chain
    BB6.Agent2EighteenthRoot.reentry18Time
    (DRegular.accumulated 9780 seed19)
    blank
    (DRegularSource.sourceSection seed19)
    (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩)
    BB6.Agent2EighteenthRoot.blank_eighteenth_reentry
    blank_nineteenth_segment

end BB6.Agent2NineteenthRoot
