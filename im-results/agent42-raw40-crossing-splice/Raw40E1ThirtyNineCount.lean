import Raw40E1TwentyCount

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1ThirtyNineCount
open BB6Coverage BB6.Agent47PartialAudit BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount BB6.Agent42Raw40E1TwentyCount

/-- The last canonical residual whose first unresolved A1 move is 1RE. -/
def lastChild : PartialMachine := child1 ⟨false,false,4⟩
def pruneLast (frontier : List (List Move × PartialMachine)) : List (List Move × PartialMachine) :=
  frontier.filter fun e => !(equalTable e.2 lastChild)
def remaining39 := pruneLast remainingAll

def e1Family (p : PartialMachine) : Bool :=
  decide (p (0,true) = some (some ⟨false,true,4⟩) ∨
          p (0,true) = some (some ⟨true,true,4⟩))

/-- The original 189-child quotient contains exactly 39 E1-family obligations. -/
theorem e1_count : (BB6.Agent19Raw40.canonicalRemaining.filter fun e => e1Family e.2).length = 39 := by decide

theorem last_count : (remainingAll.filter fun e => equalTable e.2 lastChild).length = 1 := by decide

theorem count : remaining39.length = 150 := by decide

/-- No further A1=0RE/1RE child survives the exact 39-table filter. -/
theorem e1_complete : (remaining39.filter fun e => e1Family e.2) = [] := by decide

#print axioms e1_count
#print axioms last_count
#print axioms count
#print axioms e1_complete
end BB6.Agent42Raw40E1ThirtyNineCount
