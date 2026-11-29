import Raw49C80Weighted
import Raw49Canonical37Membership
import Raw49Cut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80ParentLink
open BB6Coverage BB6.Agent31Pump
open BB6.Agent19Raw49C80
open BB6.Agent19Raw49Canonical37Membership

/-- The canonical path is exactly the parent consumed by Raw49Cut. -/
theorem exact_parent :
    p49 = BB6.Agent7Raw49Cut.parent := by decide

/-- The exact C80 one-hole table refines the canonical Raw49 parent path. -/
theorem c80_extends_p49 :
    ∀ s, p49 s = none ∨ p49 s = table s := by decide

/-- The C80 table also refines the literal parent used by the source cut. -/
theorem c80_extends_cut_parent :
    ∀ s, BB6.Agent7Raw49Cut.parent s = none ∨
      BB6.Agent7Raw49Cut.parent s = table s := by decide

/-- The local C80 leaf's weighted interface, ready for the Raw49 parent join. -/
theorem c80_weighted (m : Machine) (hm : compatible table m) :
    WeightedBound 7014 m :=
  BB6.Agent19Raw49C80.weighted m hm

/-- One aggregate theorem exposes the suffix pump, universal nonhalting,
    weighted bound, exact Raw49 parent identity, and Canonical37 membership.
    This is the single source-closure target for the whole C80 contribution. -/
theorem aggregate :
    (∀ X : List Bool,
      run0 table 84 ⟨0, [false,true], prefix ++ X⟩ =
        some ⟨0, [false,true], prefix ++ block ++ X⟩) ∧
    (∀ m, compatible table m → NeverHalts m) ∧
    (∀ m, compatible table m → WeightedBound 7014 m) ∧
    (table initialSlot = some (some ⟨true,true,1⟩)) ∧
    (∀ m, TNFQuotientCompatible table m → WeightedBound 7014 m) ∧
    (∀ s : Fin 6 × Bool, table s = none ↔ s = (0,true)) ∧
    (p49 = raw49Parent) ∧
    (p49 = BB6.Agent7Raw49Cut.parent) ∧
    (∀ s, BB6.Agent7Raw49Cut.parent s = none ∨
      BB6.Agent7Raw49Cut.parent s = table s) ∧
    (∀ s, p49 s = none ∨ p49 s = table s) ∧
    (roster37.filter (fun e => sameTable e.2 p49)).length = 1 ∧
    (roster37.filter (fun e => sameTable e.2 p49)).map Prod.fst = [49] := by
  exact ⟨opaqueTail,
    (fun m hm => never m hm),
    (fun m hm => weighted m hm),
    root,
    (fun m hm => quotientSafe m hm),
    onlyHole,
    p49_literal,
    exact_parent,
    c80_extends_cut_parent,
    c80_extends_p49,
    p49_count37,
    p49_id37⟩

#print axioms exact_parent
#print axioms c80_extends_p49
#print axioms c80_extends_cut_parent
#print axioms c80_weighted
#print axioms onlyHole
#print axioms root
#print axioms quotientSafe
#print axioms aggregate
#print axioms BB6.Agent19Raw49C80.opaqueTail
#print axioms BB6.Agent19Raw49C80.never
#print axioms BB6.Agent19Raw49C80.weighted
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_literal
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_count37
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_id37
end BB6.Agent19Raw49C80ParentLink
