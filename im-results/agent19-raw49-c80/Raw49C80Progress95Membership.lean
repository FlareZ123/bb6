import Raw49Progress95
import Raw49C80CutLink

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80Progress95Membership
open BB6Coverage
open BB6.Agent19Raw49C80

/-- Exact C80 extension predicate over the source-defined Progress95 roster. -/
def c80Extends (e : Nat × PartialMachine) : Bool :=
  decide (∀ s, e.2 s = none ∨ e.2 s = table s)

/-- C80 descends from exactly one of the 95 source-defined residuals after
    the accepted Progress97 base and the C23/C26 closures. -/
theorem c80_progress95_count :
    (BB6.Agent7Raw49Progress95.residuals.filter c80Extends).length = 1 := by decide

/-- One artifact-backed aggregate source target: the exact Raw49Cut ancestry,
    C80 nonhalting/quotient-safe weighted certificate, and Progress95 roster
    membership all travel together. -/
theorem aggregate :
    BB6.Agent19Raw49C80CutLink.aggregate ∧
    (BB6.Agent7Raw49Progress95.residuals.filter c80Extends).length = 1 := by
  exact ⟨BB6.Agent19Raw49C80CutLink.aggregate, c80_progress95_count⟩

#print axioms c80_progress95_count
#print axioms aggregate
end BB6.Agent19Raw49C80Progress95Membership
