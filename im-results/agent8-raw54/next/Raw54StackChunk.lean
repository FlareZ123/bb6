import Raw54StackInvariant
set_option autoImplicit false
namespace BB6.Agent8Raw54.StackInvariant
open BB6Coverage

def chunkCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (start len : Nat) : Bool :=
  (List.range len).all (fun k => (row c q a (start+k)).all (stateStepOK p c q a (start+k)))

theorem rowCheck_of_chunks {p : PartialMachine} {c : Cert} {q : Fin 6} {a : Bool} {w : Nat}
    (hw : 0 < w) (h : ∀ i < (rows c q a).size / w + 1, chunkCheck p c q a (i*w) w = true) :
    rowCheck p c q a = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hl' := List.mem_range.mp hl
  have hi : l/w < (rows c q a).size / w + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hl'))
  have hm := List.all_eq_true.mp (h (l/w) hi) (l%w) (List.mem_range.mpr (Nat.mod_lt l hw))
  have he : l / w * w + l % w = l := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  simpa only [he] using hm

end BB6.Agent8Raw54.StackInvariant
#print axioms BB6.Agent8Raw54.StackInvariant.rowCheck_of_chunks
