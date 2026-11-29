import F412TreeDepth6Reduction
import Raw10RefinedBox6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412OpenLeafRaw10Probe

open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent26F412TreeReduction
open BB6.Agent49Raw10RefinedCut
open BB6.Agent49Raw10RefinedBox6
open BB6.Agent49BoxBridge BB6.Agent49Box

/-- Exact product cylinder of the sole A1=0LD F412 open leaf. -/
def leafCube : BB6.Agent49Box.Box Slot Transition :=
  BB6.Agent49BoxBridge.boxOf fOpenLeaf

/-- Two product boxes intersect iff their per-slot allowed sets all intersect. -/
def intersects (a b : BB6.Agent49Box.Box Slot Transition) : Bool :=
  slots.all fun s => (a s).any fun v => v ∈ b s

#eval (openBoxes acceptedWith6).length
#eval (openBoxes acceptedWith6).map (intersects leafCube)
#eval (openBoxes acceptedWith6).map (fun r => BB6.RectCover.covered slots [r] leafCube)
#eval acceptedWith6.map (fun r => BB6.RectCover.covered slots [r] leafCube)

theorem probe : True := by trivial
#print axioms probe

end BB6.Agent26F412OpenLeafRaw10Probe
