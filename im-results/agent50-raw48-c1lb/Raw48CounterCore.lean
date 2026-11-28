import SweepPumping

namespace BB6.Agent50Raw48Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- An invariant of projected zipper configurations, with a nonempty finite
    continuation back into itself, proves all-time liveness of every compatible
    original machine. No uniform bound on the continuation cost is required. -/
theorem never_of_progress (p : PartialMachine) (Good : Z0 → Prop)
    (entry : ∃ n z, run0 p n ⟨0,[],[]⟩ = some z ∧ Good z)
    (progress : ∀ z, Good z → ∃ k z', 0 < k ∧ run0 p k z = some z' ∧ Good z')
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n, ∃ t z, n ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z ∧ Good z := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t,z,hr,hg⟩ := entry
      exact ⟨t,z,by omega,hr,hg⟩
    | succ n ih =>
      obtain ⟨t,z,ht,hr,hg⟩ := ih
      obtain ⟨k,z',hk,hs,hg'⟩ := progress z hg
      exact ⟨t+k,z',by omega,join0 hr hs,hg'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some z :=
    (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some c =>
    have H := zrun_sound p m hm t start c h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never_of_progress
end BB6.Agent50Raw48Counter
