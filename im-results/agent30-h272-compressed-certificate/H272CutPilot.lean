import H272CutFinish
namespace H272CutPilot
open H272CutCarry H272CutFinish
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option maxRecDepth 100000 in
theorem pilot : checkBlock 1 (leaf 1) (chunk 0)=true := by decide +kernel
#print axioms pilot
end H272CutPilot
