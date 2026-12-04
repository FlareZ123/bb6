import H215Transport
import H215Section
namespace H215

theorem relative_blank : relative BB6Coverage.blank = A0 blank blank := by
  unfold relative BB6Coverage.blank A0 blank
  congr 1
  funext i; cases i <;> rfl
theorem lift_blank_seed :
  ∃ e, BB6Coverage.run table 104 BB6Coverage.blank = some e ∧
    relative e = markedEdge 4 := by
  apply lift_run
  rw [relative_blank]
  exact blank_seed

theorem lift_even_return {c : BB6Coverage.Config} (n : Nat) (l : Tape)
  (h : relative c = A0 (pre [true,true] (P (4*n+8) (ZZ l))) (cons true blank)) :
  ∃ e, BB6Coverage.run table ((2*n+4)*(6*(2*n+4)+15)+14*n+59) c = some e ∧
    relative e = A0 (pre [true,true] (P (3*n+9) (Ones (2*n+1) l))) (cons true blank) := by
  apply lift_run
  rw [h]
  exact even_return n l

theorem lift_pure_residue_five {c : BB6Coverage.Config} (n : Nat)
  (h : relative c = pureEdge (6*n+5)) :
  ∃ e, BB6Coverage.run table ((3*n+2)*(6*(3*n+2)+21)+37*n+85) c = some e ∧
    relative e = markedEdge (6*n+7) := by
  apply lift_run
  rw [h]
  exact pure_residue_five n

theorem lift_marked_residue_one {c : BB6Coverage.Config} (n : Nat)
  (h : relative c = markedEdge (6*n+1)) :
  ∃ e, BB6Coverage.run table ((3*n)*(6*(3*n)+21)+37*n+73) c = some e ∧
    relative e = markedEdge (6*n+4) := by
  apply lift_run
  rw [h]
  exact marked_residue_one n

#print axioms lift_blank_seed
#print axioms lift_even_return
#print axioms lift_pure_residue_five
#print axioms lift_marked_residue_one
end H215
