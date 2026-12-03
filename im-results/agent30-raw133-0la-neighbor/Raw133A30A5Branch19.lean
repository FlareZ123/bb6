import Raw133A30A5X19Kid19

namespace BB6.Agent30Raw133A5X19
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actualChild : PartialMachine := child ⟨true,true,1⟩
def frontier := residuals actualChild 6 kid19
theorem frontier_count : frontier.length = 60 := by decide +kernel
def targetTables : List PartialMachine := [forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,false,0⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,false,3⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, none, some ⟨false,true,2⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, none, some ⟨true,false,2⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,0⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,2⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,4⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨false,false,1⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, none, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, none, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨false,true,5⟩, some ⟨false,false,0⟩, none, some ⟨true,false,4⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨false,true,5⟩, some ⟨false,false,0⟩, none, some ⟨true,false,4⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, none, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,3⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨false,true,5⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,0⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,2⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨false,true,5⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨false,true,5⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨false,true,5⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨false,true,5⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,false,3⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,3⟩, some ⟨false,false,0⟩, some ⟨true,true,3⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨true,true,0⟩, some ⟨false,false,0⟩, none, some ⟨true,false,3⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,false,1⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨false,false,3⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,1⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨false,false,3⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,4⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,true,0⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,true,0⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,true,0⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨false,false,0⟩, some ⟨true,true,4⟩, none, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩, some ⟨false,false,0⟩, none, some ⟨false,true,2⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩, some ⟨false,false,0⟩, none, some ⟨false,true,2⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨false,false,1⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,true,0⟩, some ⟨true,false,0⟩]),
forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,1⟩, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,true,0⟩, some ⟨true,false,0⟩])]
theorem frontier_exact : frontier.all (fun e => targetTables.any (fun t => tableOK e.2 t)) = true := by decide +kernel
theorem child_cover_of_residuals (B : Nat) (hb : 1000000 ≤ B)
    (hs : ∀ t ∈ targetTables, Cover (WeightedBound B) t) : Cover (WeightedBound B) actualChild := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000000 B actualChild 6 kid19 hb (by omega)
    (support6 actualChild) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked19
  · intro e he m' hm'
    change e ∈ frontier at he
    obtain ⟨t,ht,heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp frontier_exact e he)
    have htab := tableOK_sound _ _ heq
    exact (hs t ht).sound m' (htab ▸ hm')
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm
#print axioms frontier_exact
#print axioms child_cover_of_residuals
#print axioms frontier_count
end BB6.Agent30Raw133A5X19
