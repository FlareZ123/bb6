import F412TreeDepth6Reduction
import Raw10BoxCore
import Raw10FixedLeaves

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412OpenLeafRaw10Probe

open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent26F412TreeReduction BB6.Agent26F412Graft
open BB6.Agent49BoxBridge BB6.Agent49Box
open BB6.Agent13CrossRouteHeldLeaf109 BB6.Agent13Raw10FixedLeaves

/-- Existing source-bounded Raw10 rectangles, named by their original
    base-34 indices. The geometric probe does not assume their bounds. -/
def closedBoxes : List (BB6.Agent49Box.Box Slot Transition) :=
  [raw10Remainder[5]!, raw10Remainder[6]!, raw10Remainder[7]!,
   raw10Remainder[8]!, raw10Remainder[18]!, raw10Remainder[19]!,
   raw10Remainder[20]!, raw10Remainder[21]!, raw10Remainder[22]!,
   raw10Remainder[23]!, raw10Remainder[24]!]

/-- Exact remainder after the already-certified side, held, cycle and halt cuts. -/
def cuts : List PartialMachine :=
  sideTables ++ [held, cycleTable, haltTable]

def refined : List (BB6.Agent49Box.Box Slot Transition) :=
  remainder BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC cuts

def openBoxes : List (BB6.Agent49Box.Box Slot Transition) :=
  refined.filter fun r => !(BB6.RectCover.covered slots closedBoxes r)

/-- Product cylinders intersect iff every transition coordinate intersects. -/
def intersects (a b : BB6.Agent49Box.Box Slot Transition) : Bool :=
  slots.all fun s => (a s).any fun v => v ∈ b s

def disjointFromOpen (p : PartialMachine) : Bool :=
  openBoxes.all fun r => !(intersects (boxOf p) r)

/-- The sole explicit A1=0LD leaf. -/
#eval BB6.RectCover.covered slots closedBoxes (boxOf fOpenLeaf)
#eval openBoxes.length
#eval openBoxes.map (intersects (boxOf fOpenLeaf))
#eval openBoxes.map (fun r => BB6.RectCover.covered slots [r] (boxOf fOpenLeaf))
#eval closedBoxes.map (fun r => BB6.RectCover.covered slots [r] (boxOf fOpenLeaf))

/-- Cross-check every residual F412 depth-six cylinder against the same
    Raw10 rectangle complement. Indices refer to fRemaining110. -/
def coveredResidualIndices : List Nat :=
  (List.range fRemaining110.length).filter fun i =>
    let e := fRemaining110[i]!
    disjointFromOpen (fChild e.1 e.2)

#eval coveredResidualIndices

theorem probe : True := by trivial
#print axioms probe

end BB6.Agent26F412OpenLeafRaw10Probe
