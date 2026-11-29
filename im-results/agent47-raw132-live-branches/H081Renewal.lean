import H081MarkedPump

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- A finite suffix-independent escape from the three-gap section domain.
    This is NOT a blank-input reachability statement. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem syntheticGapFive_run (W : List Nat) :
    markedSectionRun 284 ⟨0::0::1::W,1,[8,39]⟩ =
      some (9776,⟨W,5,[2,27,57]⟩) := by rfl

theorem syntheticGapFive_live (W : List Nat) :
    LiveAt 9776 (sect (0::0::1::W) 1 [8,39]) (sect W 5 [2,27,57]) :=
  markedSectionRun_live (syntheticGapFive_run W)

#print axioms syntheticGapFive_run
#print axioms syntheticGapFive_live
end BB6Coverage.Agent47H081
