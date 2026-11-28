import ExactParentRays

/-!
# Exact three-level inverse tree for the #623 drain

For a fixed large-first even target, the source decoder gives at most two
possible parents.  A three-transition predecessor chain is therefore encoded
by exactly three binary branch choices.  The branch choices are not a search
over an unbounded state space: each choice is the exact inverse-image
candidate from `ExactParentRays`.

This is an intermediate source reduction.  It does not assert that any of the
eight branches is reachable from the blank root, nor that the eight-ray
necessary cone is empty.
-/

namespace BB6.Agent41ExactAncestorTree

open BB6.Agent41ExactParentRays
open BB6.Agent41DrainImageDecoder
open BB6.Agent49InverseWindowSource
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- Select one of the two exact source parents of a large-first even output. -/
def branchCandidate (left : Bool) (x y : Nat) : Option (Nat × Nat) :=
  if left then leftCandidate x y else rightCandidate x y

/-- The three successive inverse choices, starting from the terminal output. -/
def ancestor3 (x y : Nat) (b₁ b₂ b₃ : Bool) : Option (Nat × Nat) :=
  (branchCandidate b₁ x y).bind fun p =>
    (branchCandidate b₂ p.1 p.2).bind fun q =>
      branchCandidate b₃ q.1 q.2

/-- Every actual large-first even parent is one of the two exact decoder
candidates.  The Boolean records which branch was taken. -/
theorem branchCandidate_complete {a d x y : Nat}
    (hy : 20 < y) (hx : 2 * inverseBudget y ≤ x) (heven : x % 2 = 0)
    (hstep : highLevelNext (.D a d) = some (.D x y)) :
    ∃ left : Bool, branchCandidate left x y = some (a,d) := by
  have hp := (exact_parent_candidates hy hx heven).mp hstep
  rcases hp with hleft | hright
  · exact ⟨true, by simp [branchCandidate, hleft]⟩
  · exact ⟨false, by simp [branchCandidate, hright]⟩

/-- A genuine three-transition chain ending at a fixed large-first even
output is represented by one of the eight exact inverse branch words.  Each
of the three target states carries its own explicit decoder-budget premises;
these are the precise obligations a root/scale wrapper must discharge. -/
theorem three_step_chain_has_branch
    {r₁ r₂ q₁ q₂ p₁ p₂ x y : Nat}
    (hy₀ : 20 < y) (hx₀ : 2 * inverseBudget y ≤ x) (he₀ : x % 2 = 0)
    (hy₁ : 20 < p₂) (hx₁ : 2 * inverseBudget p₂ ≤ p₁) (he₁ : p₁ % 2 = 0)
    (hy₂ : 20 < q₂) (hx₂ : 2 * inverseBudget q₂ ≤ q₁) (he₂ : q₁ % 2 = 0)
    (h₁ : highLevelNext (.D p₁ p₂) = some (.D x y))
    (h₂ : highLevelNext (.D q₁ q₂) = some (.D p₁ p₂))
    (h₃ : highLevelNext (.D r₁ r₂) = some (.D q₁ q₂)) :
    ∃ b₁ b₂ b₃ : Bool, ancestor3 x y b₁ b₂ b₃ = some (r₁,r₂) := by
  obtain ⟨b₁, hb₁⟩ := branchCandidate_complete hy₀ hx₀ he₀ h₁
  obtain ⟨b₂, hb₂⟩ := branchCandidate_complete hy₁ hx₁ he₁ h₂
  obtain ⟨b₃, hb₃⟩ := branchCandidate_complete hy₂ hx₂ he₂ h₃
  exact ⟨b₁,b₂,b₃, by simp [ancestor3, hb₁, hb₂, hb₃]⟩

/-- The three binary choices form an eight-element branch alphabet. -/
theorem branch_word_count : Fintype.card (Bool × Bool × Bool) = 8 := by
  decide

/-- A blocked output row has no large-first even parent at all. -/
theorem blocked_row_has_no_parent {x y : Nat}
    (hy : 20 < y) (hx : 2 * inverseBudget y ≤ x) (heven : x % 2 = 0)
    (hb : Agent41DrainImageDecoder.blocked y) :
    ∀ a d, highLevelNext (.D a d) ≠ some (.D x y) :=
  (exact_row_gate hy hx heven).mpr hb

/-- Consequently no branch of the exact inverse tree can start at a blocked
row.  The same lemma applies at either intermediate level after substituting
that level's target coordinates and budget. -/
theorem blocked_row_has_no_branch {x y a d : Nat}
    (hy : 20 < y) (hx : 2 * inverseBudget y ≤ x) (heven : x % 2 = 0)
    (hb : Agent41DrainImageDecoder.blocked y) :
    ∀ left : Bool, branchCandidate left x y ≠ some (a,d) := by
  intro left hc
  have hstep : highLevelNext (.D a d) = some (.D x y) := by
    apply (exact_parent_candidates hy hx heven).mpr
    cases left with
    | true =>
        left
        simpa [branchCandidate] using hc
    | false =>
        right
        simpa [branchCandidate] using hc
  exact (blocked_row_has_no_parent hy hx heven hb) a d hstep

/-- Every row reached in a genuine three-transition chain is unblocked:
otherwise the corresponding incoming transition is forbidden. -/
theorem three_step_chain_rows_unblocked
    {r₁ r₂ q₁ q₂ p₁ p₂ x y : Nat}
    (hy₀ : 20 < y) (hx₀ : 2 * inverseBudget y ≤ x) (he₀ : x % 2 = 0)
    (hy₁ : 20 < p₂) (hx₁ : 2 * inverseBudget p₂ ≤ p₁) (he₁ : p₁ % 2 = 0)
    (hy₂ : 20 < q₂) (hx₂ : 2 * inverseBudget q₂ ≤ q₁) (he₂ : q₁ % 2 = 0)
    (h₁ : highLevelNext (.D p₁ p₂) = some (.D x y))
    (h₂ : highLevelNext (.D q₁ q₂) = some (.D p₁ p₂))
    (h₃ : highLevelNext (.D r₁ r₂) = some (.D q₁ q₂)) :
    ¬ Agent41DrainImageDecoder.blocked y ∧
    ¬ Agent41DrainImageDecoder.blocked p₂ ∧
    ¬ Agent41DrainImageDecoder.blocked q₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    exact (blocked_row_has_no_parent hy₀ hx₀ he₀ hb) p₁ p₂ h₁
  · intro hb
    exact (blocked_row_has_no_parent hy₁ hx₁ he₁ hb) q₁ q₂ h₂
  · intro hb
    exact (blocked_row_has_no_parent hy₂ hx₂ he₂ hb) r₁ r₂ h₃

/-- A blocked first target row annihilates every three-level inverse branch.
The same pruning theorem can be applied recursively to the intermediate
rows produced by a surviving branch. -/
theorem blocked_root_row_eliminates_ancestor3 {x y : Nat}
    (hy : 20 < y) (hx : 2 * inverseBudget y ≤ x) (heven : x % 2 = 0)
    (hb : Agent41DrainImageDecoder.blocked y) :
    ∀ b₁ b₂ b₃, ancestor3 x y b₁ b₂ b₃ = none := by
  intro b₁ b₂ b₃
  unfold ancestor3
  cases h : branchCandidate b₁ x y with
  | none => simp
  | some p =>
      have hne := blocked_row_has_no_branch
        (x := x) (y := y) (a := p.1) (d := p.2) hy hx heven hb b₁
      have hp : branchCandidate b₁ x y = some (p.1,p.2) := by
        simpa using h
      exact False.elim (hne hp)

#print axioms branchCandidate_complete
#print axioms three_step_chain_has_branch
#print axioms blocked_row_has_no_parent
#print axioms blocked_row_has_no_branch

end BB6.Agent41ExactAncestorTree
