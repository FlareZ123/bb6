import Double
namespace H023
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Bounded evaluation of the existing exact D-section, with query clock. -/
def haltClock : Nat → DCfg → Option Nat
  | 0, _ => none
  | f+1, c =>
    match (next c).2 with
    | none => some (next c).1
    | some d => (haltClock f d).map (fun n => (next c).1 + n)

theorem haltClock_sound (f : Nat) (c : DCfg) (n : Nat)
    (h : haltClock f c = some n) : run n (embed c) = none := by
  induction f generalizing c n with
  | zero => simp [haltClock] at h
  | succ f ih =>
    have hs := (next_sound c).2
    cases he : (next c).2 with
    | none =>
      have hn : (next c).1 = n := by simpa [haltClock, he] using h
      rw [← hn, hs, he]
      rfl
    | some d =>
      cases hc : haltClock f d with
      | none => simp [haltClock, he, hc] at h
      | some m =>
        have hn : (next c).1 + m = n := by simpa [haltClock, he, hc] using h
        rw [← hn, run_add, hs, he]
        simpa using ih d m hc

def preparedBad : DCfg :=
  ⟨[], false, [false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true]⟩

theorem preparedBad_shape :
    embed preparedBad = root (cons false (cons false (unary 12 5))) := rfl

theorem preparedBad_clock : haltClock 432 preparedBad = some 1338 := by decide

theorem preparedBad_halts :
    run 1338 (root (cons false (cons false (unary 12 5)))) = none := by
  rw [← preparedBad_shape]
  exact haltClock_sound 432 preparedBad 1338 preparedBad_clock

theorem good_not_safe : ∃ w, Good w ∧ run 1338 (root w) = none :=
  ⟨_, Or.inr ⟨12, 5, by decide, rfl⟩, preparedBad_halts⟩

#print axioms preparedBad_halts
#print axioms good_not_safe
end H023
