import SmallGate

namespace H023.Frontier

/-- Executable protected-suffix trace checker. It refuses to cross the
protected boundary or to make a failed primitive query. -/
def guardedRun : Nat → Cfg → Nat → Option (Cfg × Nat)
  | 0,c,n => some (c,n)
  | t+1,c,n =>
    if leftward c = true ∧ n = 0 then none
    else (step c).bind (fun c' => guardedRun t c' (nextDepth c n))

theorem guardedRun_sound {t n m : Nat} {c c' : Cfg}
    (h : guardedRun t c n = some (c',m)) :
    SafePath c n t c' m := by
  induction t generalizing c n with
  | zero =>
    simp [guardedRun] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .nil _ _
  | succ t ih =>
    by_cases hbad : leftward c = true ∧ n = 0
    · simp [guardedRun,hbad] at h
    have ok : canMove c n := by
      unfold canMove
      cases hd : leftward c <;> simp_all <;> omega
    simp only [guardedRun,if_neg hbad] at h
    cases hs : step c with
    | none => simp [hs] at h
    | some c1 =>
      simp only [hs,Option.bind_some] at h
      exact .cons ok hs (ih h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem z2_prefix_safe :
    SafePath
      (E (rep false 2 (pair false true 8 (cons false zero))) (rep true 6 zero))
      18 431 (D (cons false zero) true (unary 9 11)) 1 := by
  apply guardedRun_sound
  rfl

#print axioms guardedRun_sound
#print axioms z2_prefix_safe
end H023.Frontier
