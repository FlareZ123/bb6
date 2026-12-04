import H215Evaluator
namespace H215.Compressed
theorem walk_add (a b : Nat) (c : Cursor) :
  walk (a+b) c = (walk a c).bind (walk b) := by
  induction a generalizing c with
  | zero => simp [walk]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [walk]
    cases h : advanceCursor c with
    | none => rfl
    | some e => exact ih e
theorem walk_join {a b : Nat} {c d e : Cursor}
    (h₁ : walk a c = some d) (h₂ : walk b d = some e) :
    walk (a+b) c = some e := by
  rw [walk_add,h₁]
  exact h₂
end H215.Compressed
