import Raw56LEMotif22621
import WeightedTNFQueueOrbit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent1Raw56.LEMotifQuotient.M22621
open BB6Coverage BB6.Agent13BlankDelay

abbrev table := BB6.Agent1Raw56.LEMotif.M22621.table

/-- A root-fixing state renaming preserves ordinary nonhalting. -/
theorem never_quotient_of_compatible (p : PartialMachine)
    (h : ∀ m, compatible p m → NeverHalts m) :
    ∀ m, TNFQuotientCompatible p m → NeverHalts m := by
  intro m hm
  rcases hm with ⟨e, he0, hc⟩
  have hn : NeverHalts (renameTable e m) := h (renameTable e m) hc
  have hblank : renameConfig e blank = blank := by
    simp [renameConfig, blank, he0]
  have hr (n : Nat) :
      run (renameTable e m) n blank = (run m n blank).map (renameConfig e) := by
    simpa only [hblank] using rename_run e m blank n
  unfold NeverHalts at hn ⊢
  intro n
  have h := hn n
  rw [hr] at h
  cases he : run m n blank <;> simp [he] at h ⊢

/-- The finite-stack motif certificate is valid on the full TNF state-renaming
    quotient, not only on the literal canonical state labels. -/
theorem never (m : Machine) (hm : TNFQuotientCompatible table m) : NeverHalts m :=
  never_quotient_of_compatible table
    (fun m' hm' => BB6.Agent1Raw56.LEMotif.M22621.never m' hm') m hm

#print axioms never_quotient_of_compatible
#print axioms never
end BB6.Agent1Raw56.LEMotifQuotient.M22621
