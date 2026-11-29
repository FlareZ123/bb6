import Raw49C80Weighted
import Raw49Cut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80CutLink
open BB6Coverage BB6.Agent50TNFPilot
open BB6.Agent19Raw49C80

/-- C80 refines the exact seven-hole parent consumed by Raw49Cut. -/
theorem c80_extends_parent :
    ∀ s, BB6.Agent7Raw49Cut.parent s = none ∨
      BB6.Agent7Raw49Cut.parent s = table s := by decide

/-- Among the exact 121 residuals left by Raw49Cut's depth-four first-hole
    audit, exactly one is extended by the C80 one-hole table. This certifies
    the authentic first-hole ancestry, not merely root-table compatibility. -/
theorem c80_residual_count :
    (BB6.Agent7Raw49Cut.remaining.filter
      (fun e => decide (∀ s, e.2 s = none ∨ e.2 s = table s))).length = 1 := by decide

/-- Aggregate the local C80 pump with its actual Raw49Cut residual ancestry
    and the quotient-safe weighted interface used by the parent consumer. -/
theorem aggregate :
    (∀ X : List Bool,
      run0 table 84 ⟨0, [false,true], prefix ++ X⟩ =
        some ⟨0, [false,true], prefix ++ block ++ X⟩) ∧
    (∀ m, compatible table m → NeverHalts m) ∧
    (∀ m, compatible table m → WeightedBound 7014 m) ∧
    (table initialSlot = some (some ⟨true,true,1⟩)) ∧
    (∀ m, TNFQuotientCompatible table m → WeightedBound 7014 m) ∧
    (∀ s : Fin 6 × Bool, table s = none ↔ s = (0,true)) ∧
    (∀ s, BB6.Agent7Raw49Cut.parent s = none ∨
      BB6.Agent7Raw49Cut.parent s = table s) ∧
    (BB6.Agent7Raw49Cut.remaining.filter
      (fun e => decide (∀ s, e.2 s = none ∨ e.2 s = table s))).length = 1 := by
  exact ⟨opaqueTail,
    (fun m hm => never m hm),
    (fun m hm => weighted m hm),
    root,
    (fun m hm => quotientSafe m hm),
    onlyHole,
    c80_extends_parent,
    c80_residual_count⟩

#print axioms c80_extends_parent
#print axioms c80_residual_count
#print axioms aggregate
#print axioms BB6.Agent19Raw49C80.opaqueTail
#print axioms BB6.Agent19Raw49C80.never
#print axioms BB6.Agent19Raw49C80.weighted
#print axioms BB6.Agent19Raw49C80.quotientSafe
end BB6.Agent19Raw49C80CutLink
