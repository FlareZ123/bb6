import Raw140725Wide
import WideBlockSource

namespace BB6.Agent15.Raw140725WideCover
open BB6Coverage BB6.Agent13BlankDelay

def p : PartialMachine := BB6BlockFAR.partialTable Raw140725Wide.machine

theorem rest : ∀ slot : Slot, slot ≠ (3,true) → ∃ mv, p slot = some (some mv) := by
  intro slot hs
  rcases slot with ⟨⟨i,hi⟩,b⟩
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst i <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

theorem delays : possibleDelays (refine p (3,true) none) 0 = [0] := by decide

theorem weighted : ∀ m, compatible p m → WeightedBound 9455594 m :=
  BB6WideBlock.query_to_last_hole Raw140725Wide.machine 9455594 9455593 (3,true)
    Raw140725Wide.primitive_query (by decide) rest (by change ∀ d ∈ possibleDelays (refine p (3,true) none) 0, d+9455593+1 ≤ 9455594; rw [delays]; simp)

theorem cover : Cover (WeightedBound 9455594) p := .leaf p weighted

#print axioms weighted
#print axioms cover
end BB6.Agent15.Raw140725WideCover
