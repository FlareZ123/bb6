import H272ContPilot100Part1

namespace H272ContPilot100
open H272Region H272Continuation H272Guard3 H272ContApply
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def e0 : ResetSummary := ⟨22,6,15032385448,20043180624,107⟩
theorem es0 : e0.Sound := sweep_sound (w := [.ds 29,.one .U,.one .W]) (by decide +kernel)
theorem root0 : Rch (resetPoint 6 19574889183) (resetPoint 6 19574910079) := by
  have hd : Detour 6 19574889183 107 1 20789 := detour_of_summary es0 (by decide +kernel)
  exact cont_root c98 (mem_sound (by decide +kernel)) hd
theorem checkedPath : Rch (resetPoint 6 19574889183) (resetPoint 6 19574910079) :=
  root0
#print axioms checkedPath
end H272ContPilot100
