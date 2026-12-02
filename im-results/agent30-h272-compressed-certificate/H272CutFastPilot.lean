import H272CutFast
namespace H272CutFastPilot
open H272CutCarry H272CutFinish H272CutFast
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pilot : checkBlockFast 1 (leaf 1) (chunk 0)=true := by decide +kernel
#print axioms pilot
end H272CutFastPilot
