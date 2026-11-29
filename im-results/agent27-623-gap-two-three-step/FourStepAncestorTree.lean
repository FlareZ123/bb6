import ExactAncestorTree

/-!
# Exact four-step predecessor tree for the #623 large-first sector

The existing three-step tree stops one source transition before the
fifth-predecessor eight-ray state.  This file adds the fourth inverse
choice without weakening any of the per-row decoder hypotheses.
-/

namespace BB6.Agent27FourStepAncestorTree

open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49InverseWindowSource
open BB6.Agent41DrainImageDecoder
open BB6.Agent41ExactParentRays
open BB6.Agent41ExactAncestorTree

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Four successive exact inverse choices, starting at the terminal target. -/
def ancestor4 (a d : Nat) (b₁ b₂ b₃ b₄ : Bool) : Option (Nat × Nat) :=
  (branchCandidate b₁ a d).bind (fun p =>
    (branchCandidate b₂ p.1 p.2).bind (fun q =>
      (branchCandidate b₃ q.1 q.2).bind (fun r =>
        branchCandidate b₄ r.1 r.2)))

/-- Every authentic four-transition chain ending at a large-first even
terminal predecessor has one of the 16 exact inverse branch words.  Each of
the four target rows carries its own independently checked decoder budget. -/
theorem four_step_chain_has_branch
    {r₁ r₂ q₁ q₂ p₁ p₂ x y a d : Nat}
    (hy₀ : 20 < d) (hx₀ : 2 * inverseBudget d ≤ a) (he₀ : a % 2 = 0)
    (hy₁ : 20 < y) (hx₁ : 2 * inverseBudget y ≤ x) (he₁ : x % 2 = 0)
    (hy₂ : 20 < p₂) (hx₂ : 2 * inverseBudget p₂ ≤ p₁) (he₂ : p₁ % 2 = 0)
    (hy₃ : 20 < q₂) (hx₃ : 2 * inverseBudget q₂ ≤ q₁) (he₃ : q₁ % 2 = 0)
    (h₁ : highLevelNext (.D x y) = some (.D a d))
    (h₂ : highLevelNext (.D p₁ p₂) = some (.D x y))
    (h₃ : highLevelNext (.D q₁ q₂) = some (.D p₁ p₂))
    (h₄ : highLevelNext (.D r₁ r₂) = some (.D q₁ q₂)) :
    ∃ b₁ b₂ b₃ b₄ : Bool, ancestor4 a d b₁ b₂ b₃ b₄ = some (r₁,r₂) := by
  obtain ⟨b₁,hb₁⟩ := branchCandidate_complete hy₀ hx₀ he₀ h₁
  obtain ⟨b₂,hb₂⟩ := branchCandidate_complete hy₁ hx₁ he₁ h₂
  obtain ⟨b₃,hb₃⟩ := branchCandidate_complete hy₂ hx₂ he₂ h₃
  obtain ⟨b₄,hb₄⟩ := branchCandidate_complete hy₃ hx₃ he₃ h₄
  refine ⟨b₁,b₂,b₃,b₄,?_⟩
  simpa [ancestor4,hb₁,hb₂,hb₃,hb₄]

/-- All four rows in an authentic chain are outside the exact drain-image
blocker.  This is the branch-independent form of the 16-word tree. -/
theorem four_step_chain_rows_unblocked
    {r₁ r₂ q₁ q₂ p₁ p₂ x y a d : Nat}
    (hy₀ : 20 < d) (hx₀ : 2 * inverseBudget d ≤ a) (he₀ : a % 2 = 0)
    (hy₁ : 20 < y) (hx₁ : 2 * inverseBudget y ≤ x) (he₁ : x % 2 = 0)
    (hy₂ : 20 < p₂) (hx₂ : 2 * inverseBudget p₂ ≤ p₁) (he₂ : p₁ % 2 = 0)
    (hy₃ : 20 < q₂) (hx₃ : 2 * inverseBudget q₂ ≤ q₁) (he₃ : q₁ % 2 = 0)
    (h₁ : highLevelNext (.D x y) = some (.D a d))
    (h₂ : highLevelNext (.D p₁ p₂) = some (.D x y))
    (h₃ : highLevelNext (.D q₁ q₂) = some (.D p₁ p₂))
    (h₄ : highLevelNext (.D r₁ r₂) = some (.D q₁ q₂)) :
    ¬ blocked d ∧ ¬ blocked y ∧ ¬ blocked p₂ ∧ ¬ blocked q₂ := by
  have h0 : ¬ (∀ u v, highLevelNext (.D u v) ≠ some (.D a d)) := by
    intro h
    exact h x y h₁
  have h1 : ¬ (∀ u v, highLevelNext (.D u v) ≠ some (.D x y)) := by
    intro h
    exact h p₁ p₂ h₂
  have h2 : ¬ (∀ u v, highLevelNext (.D u v) ≠ some (.D p₁ p₂)) := by
    intro h
    exact h q₁ q₂ h₃
  have h3 : ¬ (∀ u v, highLevelNext (.D u v) ≠ some (.D q₁ q₂)) := by
    intro h
    exact h r₁ r₂ h₄
  refine ⟨?_,?_,?_,?_⟩
  · intro hb
    exact h0 ((exact_row_gate hy₀ hx₀ he₀).mpr hb)
  · intro hb
    exact h1 ((exact_row_gate hy₁ hx₁ he₁).mpr hb)
  · intro hb
    exact h2 ((exact_row_gate hy₂ hx₂ he₂).mpr hb)
  · intro hb
    exact h3 ((exact_row_gate hy₃ hx₃ he₃).mpr hb)

#print axioms four_step_chain_has_branch
#print axioms four_step_chain_rows_unblocked

end BB6.Agent27FourStepAncestorTree
