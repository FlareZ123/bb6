import Raw40LocalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1EighteenCount
open BB6Coverage BB6.Agent47PartialAudit BB6.Agent47CanonicalFrontier

def a0RE : PartialMachine := refine BB6.Agent19Raw40.parent (0,true) (some ⟨false,true,4⟩)
def child (mv : Move) : PartialMachine := refine a0RE (4,true) (some mv)

/-- Exactly the eighteen E1 cylinders classified in this invocation.
    E1=0LF is deliberately excluded. -/
def closed : List PartialMachine := [
  child ⟨false,false,0⟩,
  child ⟨false,false,1⟩,
  child ⟨false,false,4⟩,
  child ⟨false,true,1⟩,
  child ⟨false,true,2⟩,
  child ⟨false,true,3⟩,
  child ⟨false,true,4⟩,
  child ⟨false,true,5⟩,
  child ⟨true,false,0⟩,
  child ⟨true,false,1⟩,
  child ⟨true,false,2⟩,
  child ⟨true,false,4⟩,
  child ⟨true,false,5⟩,
  child ⟨true,true,1⟩,
  child ⟨true,true,2⟩,
  child ⟨true,true,3⟩,
  child ⟨true,true,4⟩,
  child ⟨true,true,5⟩]

def equalTable (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun s => [false,true].all fun b => decide (p (s,b)=q (s,b))
theorem equalTable_sound (p q : PartialMachine) (h : equalTable p q = true) : p = q := by
  funext s
  rcases s with ⟨q',b⟩
  have hq := List.all_eq_true.mp h q' (List.mem_finRange q')
  have hb : b ∈ [false,true] := by cases b <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp hq b hb)

def prune (frontier : List (List Move × PartialMachine)) : List (List Move × PartialMachine) :=
  frontier.filter fun e => !(closed.any (equalTable e.2))

def remaining := prune BB6.Agent19Raw40.canonicalRemaining

theorem count : remaining.length = 171 := by decide
theorem removed_count :
    (BB6.Agent19Raw40.canonicalRemaining.filter fun e => closed.any (equalTable e.2)).length = 18 := by decide

#print axioms count
#print axioms removed_count
end BB6.Agent42Raw40E1EighteenCount
