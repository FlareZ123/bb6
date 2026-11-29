import BB429BlankD234
import BB429ExactLowReturnPump

namespace BB429.CoarseExit

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/--
The genuine blank-root trajectory, after the already certified d=234 return,
reaches the next prepared scale state (m=3,d=22).  This is an exact
kernel-reduced run of 71,063 accelerator steps from prepared (2,374).
-/
theorem prepared2_374_to_prepared3_22 :
    run 71063 (prepared 2 374) = some (prepared 3 22) := by
  decide

theorem blank_hits_prepared3_22 :
    run 75483 (0,0) = some (prepared 3 22) := by
  have hEntry := blank_hits_d234_m2
  have h234 : run 31 (prepared 2 234) = some (prepared 2 374) := by
    decide
  have hTail := prepared2_374_to_prepared3_22
  rw [show 75483 = 4389 + 31 + 71063 by omega, run_add, hEntry]
  simp only [Option.bind_some]
  rw [run_add, h234]
  simp only [Option.bind_some]
  exact hTail

/--
The blank root therefore reaches prepared (3,778) after exactly 75,655
accelerator steps.  The last 172 steps use the exact low-return band
generalization, not a bounded simulator assertion.
-/
theorem blank_hits_prepared3_778 :
    run 75655 (0,0) = some (prepared 3 778) := by
  rw [show 75655 = 75483 + 172 by omega, run_add, blank_hits_prepared3_22]
  simp only [Option.bind_some]
  exact BB429.LowReturnBand.m3_d22_to778

#print axioms prepared2_374_to_prepared3_22
#print axioms blank_hits_prepared3_778

end BB429.CoarseExit
