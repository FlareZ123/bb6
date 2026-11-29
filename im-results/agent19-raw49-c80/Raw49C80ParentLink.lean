import Raw49C80CutLink
import Raw49Canonical37Membership

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80ParentLink
open BB6Coverage
open BB6.Agent19Raw49C80
open BB6.Agent19Raw49C80CutLink
open BB6.Agent19Raw49Canonical37Membership

/-- The canonical Raw49 path is exactly the parent used by Raw49Cut. -/
theorem exact_parent :
    p49 = BB6.Agent7Raw49Cut.parent := by decide

/-- The C80 leaf refines the exact path-addressed Raw49 parent. -/
theorem c80_extends_p49 :
    ∀ s, p49 s = none ∨ p49 s = table s := by
  intro s
  rw [exact_parent]
  exact c80_extends_parent s

/-- Final local aggregate: C80's exact Raw49Cut ancestry and finite trajectory
    certificate, together with exact source Canonical37 parent membership. -/
theorem aggregate :
    BB6.Agent19Raw49C80CutLink.aggregate ∧
    (p49 = raw49Parent) ∧
    (p49 = BB6.Agent7Raw49Cut.parent) ∧
    (∀ s, p49 s = none ∨ p49 s = table s) ∧
    (roster37.filter (fun e => sameTable e.2 p49)).length = 1 ∧
    (roster37.filter (fun e => sameTable e.2 p49)).map Prod.fst = [49] := by
  exact ⟨BB6.Agent19Raw49C80CutLink.aggregate,
    p49_literal,
    exact_parent,
    c80_extends_p49,
    p49_count37,
    p49_id37⟩

#print axioms exact_parent
#print axioms c80_extends_p49
#print axioms aggregate
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_literal
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_count37
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_id37
end BB6.Agent19Raw49C80ParentLink
