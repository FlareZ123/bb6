import Raw45SwapWeighted
namespace BB6.Agent24Raw45LBSwapNever
open BB6Coverage BB6.Agent24Raw45SwapWeighted

private theorem swapMove_inv (mv : Move) : renameMove swapEF (renameMove swapEF mv) = mv := by
  cases mv with
  | mk w r q => simp [renameMove,swapEF,swap_inv]

private theorem swapCompatible (p : PartialMachine) (m : Machine)
    (hm : compatible (swapPartial p) m) : compatible p (renameTable swapEF m) := by
  intro s t ht
  rcases s with ⟨q,a⟩
  have h : swapPartial p (swap q,a) = some (t.map (renameMove swapEF)) := by
    simp [swapPartial,swap_inv,ht]
  have h' := hm _ _ h
  change (m (swap q,a)).map (renameMove swapEF) = t
  rw [h']
  cases t <;> simp [swapMove_inv]

/-- Transport a nonhalting cylinder through exact E/F relabeling. -/
theorem swapNever {p : PartialMachine}
    (hn : ∀ m, compatible p m → NeverHalts m) :
    ∀ m, compatible (swapPartial p) m → NeverHalts m := by
  intro m hm n
  have h := hn (renameTable swapEF m) (swapCompatible p m hm) n
  have hb : renameConfig swapEF blank = blank := by rfl
  have hr := rename_run swapEF m blank n
  rw [hb] at hr
  rw [hr] at h
  -- The source bridge yields the same blank configuration as emptyAt 0;
  -- normalize before case-splitting so the contradiction is kernel-visible.
  have hblank : blank = emptyAt 0 := rfl
  rw [← hblank] at h
  cases he : run m n blank with
  | none => simp [he] at h
  | some c => rfl

#print axioms swapNever
end BB6.Agent24Raw45LBSwapNever
