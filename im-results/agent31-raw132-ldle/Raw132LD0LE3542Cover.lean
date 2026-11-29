import Agent46CanonicalCut
import Raw132LD0LE3542
import Lean.Elab.Tactic.Omega

namespace BB6.Agent31Raw132LD0LE3542Cover
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
theorem eq_table : BB6.Agent31Raw132LD0LE3542.table = FAR.fromCodes [7,15,11,3,13,24,17,20,14,16,2,0] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,3,13,24,17,20,14,16,2,0]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible BB6.Agent31Raw132LD0LE3542.table m := by rw [eq_table]; exact hm
  exact weighted_of_never B m (BB6.Agent31Raw132LD0LE3542.never m h)
#print axioms cover
end BB6.Agent31Raw132LD0LE3542Cover
