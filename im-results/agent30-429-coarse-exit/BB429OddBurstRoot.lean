import BB429OddBurstPump
namespace BB429.OddBurstPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem root_entry : run 4370 (0,0) = some (prepared 2 150) := by decide +kernel

theorem root_exit : run 4389 (0,0) = some (prepared 2 234) := by
  rw [show 4389=4370+length 2 1 by decide,run_add,root_entry]
  exact repeat_pump 2 1 150 1 (by decide) (by decide) (by unfold inBand center; decide) (by unfold inBand center shift; decide)

theorem root_second_entry : run 4846 (0,0)=some (prepared 2 2538) := by decide +kernel

/-- All fifteen consecutive returns are produced by the symbolic pump,
    rather than by a separately replayed 225-step trace. -/
theorem root_second_exit : run 5071 (0,0)=some (prepared 2 3438) := by
  rw [show 5071=4846+length 2 0*15 by decide,run_add,root_second_entry]
  exact repeat_pump 2 0 2538 15 (by decide) (by decide)
    (by unfold inBand center; decide) (by unfold inBand center shift; decide)

#print axioms root_second_entry
#print axioms root_second_exit
#print axioms root_entry
#print axioms root_exit
end BB429.OddBurstPump
