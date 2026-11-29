import Raw23
import R4Parent
import CryptidSiblings
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent35Raw23
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit
open BB6.Agent1Raw23

abbrev known4 := BB6.Agent47R4Parent.r4.parent
abbrev known6 := BB6.Agent50CryptidSiblings.r6.parent

def isKnown (e : List Move × PartialMachine) : Bool :=
  tableOK e.2 known4 || tableOK e.2 known6

def remaining := frontier.filter fun e => !(isKnown e)

theorem known4_mem : frontier.any (fun e => tableOK e.2 known4) = true := by decide
theorem known6_mem : frontier.any (fun e => tableOK e.2 known6) = true := by decide
theorem known_removed_exactly_two : remaining.length + 2 = frontier.length := by decide

/-- Consume the two *entire* previously certified two-hole parents, preserving every other residual. -/
theorem refinement_with_known (T : Nat) (hT : 1000 ≤ T)
    (h4 : ∀ m, compatible known4 m → WeightedBound T m)
    (h6 : ∀ m, compatible known6 m → WeightedBound T m)
    (hrest : ∀ e ∈ remaining, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible parent m) : WeightedBound T m := by
  apply parent_refinement T hT _ m hm
  intro e he m' hm'
  by_cases h4e : tableOK e.2 known4 = true
  · rw [tableOK_sound _ _ h4e] at hm'
    exact h4 m' hm'
  by_cases h6e : tableOK e.2 known6 = true
  · rw [tableOK_sound _ _ h6e] at hm'
    exact h6 m' hm'
  have h4f : tableOK e.2 known4 = false := Bool.eq_false_of_not_eq_true h4e
  have h6f : tableOK e.2 known6 = false := Bool.eq_false_of_not_eq_true h6e
  apply hrest e _ m' hm'
  exact List.mem_filter.mpr ⟨he,by simp [isKnown,h4f,h6f]⟩

#print axioms known4_mem
#print axioms known6_mem
#print axioms known_removed_exactly_two
#print axioms refinement_with_known
end BB6.Agent35Raw23
