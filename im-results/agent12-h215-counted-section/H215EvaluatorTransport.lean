import H215Evaluator
import H215Transport
namespace H215.Compressed
theorem lift_walk {fuel : Nat} {d : Cursor} {c : BB6Coverage.Config}
    (h : walk fuel cursorSeed = some d) (hc : relative c = A0 blank blank) :
    ∃ e, BB6Coverage.run table d.time c = some e ∧ relative e = sem d.cfg := by
  apply lift_run
  rw [hc]
  exact walk_seed_sound h
#print axioms lift_walk
end H215.Compressed
