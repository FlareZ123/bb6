import Raw49C80
import Raw49C80Counter
import Raw49Cut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80CutLink
open BB6Coverage
open BB6.Agent19Raw49C80
open BB6.Agent19Raw49C80Counter

/-- C80 refines the exact seven-hole parent consumed by Raw49Cut. -/
theorem c80_extends_parent :
    ∀ s, BB6.Agent7Raw49Cut.parent s = none ∨
      BB6.Agent7Raw49Cut.parent s = table s := by decide

/-- Among the exact 121 residuals left by Raw49Cut's depth-four first-hole
    audit, exactly one is extended by the C80 one-hole table. -/
theorem c80_residual_count :
    (BB6.Agent7Raw49Cut.remaining.filter
      (fun e => decide (∀ s, e.2 s = none ∨ e.2 s = table s))).length = 1 := by decide

/-- The local C80 certificate: exact blank entry, suffix-parametric 34-step
    rewrite, six verified long-phase samples, binary counter encoding, unique
    hole, and exact Raw49Cut residual ancestry. No nonhalting or weighted
    bound is claimed until the universal long-phase counter lemma is proved. -/
theorem aggregate :
    (run0 table 40 ⟨0, [], []⟩ = some ⟨0, [false,true], prefixA⟩) ∧
    (run0 table 158 ⟨0, [], []⟩ =
      some ⟨0, [false,true], prefixA ++ block ++ counter1⟩) ∧
    (∀ X : List Bool,
      run0 table 34 ⟨0, [false,true], prefixB ++ X⟩ =
        some ⟨0, [false,true], prefixA ++ block ++ X⟩) ∧
    (run0 table 110 ⟨0, [false,true], prefixA ++ block ++ counter1⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ counter2⟩) ∧
    (run0 table 120 ⟨0, [false,true], prefixA ++ block ++ block ++ counter2⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ counter3⟩) ∧
    (run0 table 154 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ counter3⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ counter4⟩) ∧
    (run0 table 156 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ block ++ counter4⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ block ++ counter5⟩) ∧
    (run0 table 182 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ block ++ block ++ counter5⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ block ++ block ++ counter6⟩) ∧
    (run0 table 192 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ block ++ block ++ block ++ counter6⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ block ++ block ++ block ++ counter7⟩) ∧
    (counter 1 = counter1) ∧ (counter 2 = counter2) ∧
    (counter 3 = counter3) ∧ (counter 4 = counter4) ∧
    (counter 5 = counter5) ∧ (counter 6 = counter6) ∧
    (counter 7 = counter7) ∧
    (longCost 1 = 110) ∧ (longCost 2 = 120) ∧
    (longCost 3 = 154) ∧ (longCost 4 = 156) ∧
    (longCost 5 = 182) ∧ (longCost 6 = 192) ∧
    (∀ s : Fin 6 × Bool, table s = none ↔ s = (0,true)) ∧
    (∀ s, BB6.Agent7Raw49Cut.parent s = none ∨
      BB6.Agent7Raw49Cut.parent s = table s) ∧
    (BB6.Agent7Raw49Cut.remaining.filter
      (fun e => decide (∀ s, e.2 s = none ∨ e.2 s = table s))).length = 1 := by
  exact ⟨entry40, entryA1, shortMacro, longMacro1, longMacro2,
    longMacro3, longMacro4, longMacro5, longMacro6,
    counter1_eq, counter2_eq, counter3_eq, counter4_eq,
    counter5_eq, counter6_eq, counter7_eq,
    longCost1, longCost2, longCost3, longCost4, longCost5, longCost6,
    onlyHole, c80_extends_parent, c80_residual_count⟩

#print axioms c80_extends_parent
#print axioms c80_residual_count
#print axioms aggregate
#print axioms BB6.Agent19Raw49C80.entryA1
#print axioms BB6.Agent19Raw49C80.shortMacro
#print axioms BB6.Agent19Raw49C80.longMacro6
end BB6.Agent19Raw49C80CutLink
