import H272CutHalf

namespace H272CutHalfPilot
open H272CutCarry H272CutFinish H272CutHalf
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pilot : checkBlockHalf 1 (leaf 1) (chunk 0)=true := by decide +kernel
#print axioms pilot
end H272CutHalfPilot
