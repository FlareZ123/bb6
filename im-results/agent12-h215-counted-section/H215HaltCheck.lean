import H215Evaluator
namespace H215.Compressed

theorem rawAdvance_none {c : Cfg} (h : rawAdvance c = none) :
    step (sem c) = none := by
  unfold rawAdvance at h
  cases hc : raw c with
  | none => simpa [hc] using (raw_sound c).symm
  | some d => simp [hc] at h

theorem advance_none {c : Cfg} (h : advance c = none) :
    step (sem c) = none := by
  unfold advance at h
  cases hc : choose c with
  | none => rw [hc] at h; exact rawAdvance_none h
  | some ch =>
    rcases ch with ⟨op,l,r⟩
    rw [hc] at h
    cases ha : applySpec c (spec op l r) with
    | none => simp only [ha] at h; exact rawAdvance_none h
    | some pair =>
      rcases pair with ⟨n,d⟩
      simp only [ha] at h
      split at h
      · contradiction
      · exact rawAdvance_none h

theorem walk_halt_endpoint {fuel : Nat} {d : Cursor}
    (h : walk fuel cursorSeed = some d) (hh : advance d.cfg = none) :
    run d.time (A0 blank blank) = some (sem d.cfg) ∧ step (sem d.cfg) = none :=
  ⟨walk_seed_sound h,advance_none hh⟩

#print axioms advance_none
#print axioms walk_halt_endpoint
end H215.Compressed
