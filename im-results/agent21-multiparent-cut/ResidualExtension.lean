import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent21ResidualExtension
open BB6Coverage BB6.Agent46CanonicalCut

/-- Every unresolved residual retains every transition already assigned by
    its parent table. This is the exact monotonicity needed to compose a
    source-accepted Cover of a child cylinder into an ancestor cut. -/
theorem residuals_extend (B : Nat) (p : PartialMachine) (cut : Nat) (t : Cut)
    (hcheck : check B p cut t = true) :
    ∀ e ∈ residuals p cut t, ∀ slot tr, p slot = some tr → e.2 slot = some tr := by
  induction t generalizing p cut with
  | unresolved =>
      intro e he slot tr hp
      have heq : e = ([], p) := by simpa [residuals] using he
      subst e
      exact hp
  | closed _ =>
      simp [residuals] at he
  | bounded _ _ _ =>
      simp [residuals] at he
  | state _ =>
      simp [residuals] at he
  | split n s kids ih =>
      have hv : BB6.Agent10ZipAudit.zipQueryOK B p n s = true ∧
          BB6.Agent31ThreeHole.allMoves (fun mv =>
            if mv.next.val ≤ cut then
              check B (refine p s (some mv)) (nextCut cut mv) (kids mv)
            else true) = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      obtain ⟨_, hhole, _⟩ := BB6.Agent10ZipAudit.zipQueryOK_sound hv.1
      intro e he slot tr hp
      simp only [residuals] at he
      obtain ⟨mv, hmv, he⟩ := List.mem_flatMap.mp he
      obtain ⟨e', he', heq⟩ := List.mem_map.mp he
      have hle : mv.next.val ≤ cut := of_decide_eq_true (List.mem_filter.mp hmv).2
      have hchild := BB6.Agent31ThreeHole.allMoves_sound _ hv.2 mv
      rw [if_pos hle] at hchild
      have hp' : (refine p s (some mv)) slot = some tr := by
        by_cases hs : s = slot
        · subst slot
          rw [hhole] at hp
          cases hp
        · simpa [refine, hs] using hp
      have hext := ih mv (refine p s (some mv)) (nextCut cut mv) hchild e' he' slot tr hp'
      rw [← heq]
      exact hext

/-- Compatibility with a refinement implies compatibility with its parent.
    No state quotient or behavioral assumption is involved. -/
theorem compatible_of_extension {p q : PartialMachine} {m : Machine}
    (hExt : ∀ slot tr, p slot = some tr → q slot = some tr)
    (hm : compatible q m) : compatible p m := by
  intro slot tr hp
  exact hm slot tr (hExt slot tr hp)

/-- Every completion of a residual is also a completion of the original
    partial table from which the checked residual tree was generated. -/
theorem residual_compatible_parent (B : Nat) (p : PartialMachine) (cut : Nat)
    (t : Cut) (hcheck : check B p cut t = true)
    (e : List Move × PartialMachine) (he : e ∈ residuals p cut t)
    (m : Machine) (hm : compatible e.2 m) : compatible p m := by
  apply compatible_of_extension (residuals_extend B p cut t hcheck e he)
  exact hm

#print axioms residuals_extend
#print axioms compatible_of_extension
#print axioms residual_compatible_parent

end BB6.Agent21ResidualExtension
