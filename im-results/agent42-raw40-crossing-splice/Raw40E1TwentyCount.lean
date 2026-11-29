import Raw40E1EighteenCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1TwentyCount
open BB6Coverage BB6.Agent47PartialAudit BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount

def a1RE : PartialMachine := refine BB6.Agent19Raw40.parent (0,true) (some ⟨true,true,4⟩)
def child1 (mv : Move) : PartialMachine := refine a1RE (4,true) (some mv)
def extra : List PartialMachine := [
  child ⟨false,false,5⟩,
  child1 ⟨false,false,0⟩,
  child1 ⟨false,false,1⟩,
  child1 ⟨false,false,2⟩,
  child1 ⟨false,false,3⟩,
  child1 ⟨false,false,5⟩,
  child1 ⟨false,true,1⟩,
  child1 ⟨false,true,2⟩,
  child1 ⟨false,true,3⟩,
  child1 ⟨false,true,4⟩,
  child1 ⟨false,true,5⟩,
  child1 ⟨true,false,1⟩,
  child1 ⟨true,false,2⟩,
  child1 ⟨true,false,3⟩,
  child1 ⟨true,false,4⟩,
  child1 ⟨true,false,5⟩,
  child1 ⟨true,true,1⟩,
  child1 ⟨true,true,2⟩,
  child1 ⟨true,true,4⟩,
  child1 ⟨true,true,5⟩]
def allClosed : List PartialMachine := closed ++ extra
def pruneExtra (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  frontier.filter fun e => !(extra.any (equalTable e.2))
def remainingExtra := pruneExtra BB6.Agent19Raw40.canonicalRemaining
def remainingAll := pruneExtra remaining
theorem countExtra : remainingExtra.length = 169 := by decide
theorem countAll : remainingAll.length = 151 := by decide
theorem closed_count : allClosed.length = 38 := by decide
#print axioms countExtra
#print axioms countAll
#print axioms closed_count
end BB6.Agent42Raw40E1TwentyCount
