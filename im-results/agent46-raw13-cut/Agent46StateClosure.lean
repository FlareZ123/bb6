import LateStateClosure

namespace BB6.Agent46StateClosure
open BB6Coverage

/-- Original checker: a finite, ordinary, forward-closed state set containing A. -/
def initialStateCheck (p : PartialMachine) (mask : Nat) : Bool :=
  mask.testBit 0 && (List.finRange 6).all fun q =>
    if mask.testBit q.val then [false, true].all fun b =>
      match p (q,b) with
      | some (some mv) => mask.testBit mv.next.val
      | _ => false
    else true

theorem initialStateCheck_sound (p : PartialMachine) (mask : Nat)
    (h : initialStateCheck p mask = true) : ∀ m, compatible p m → NeverHalts m := by
  apply BB6.Agent9LateStateClosure.sound p 0 mask
  exact h

/-- Preserve every old state-mask witness; also accept 64*n+mask where
    a known blank prefix of n steps enters the six-bit closed state set. -/
def stateCheck (p : PartialMachine) (mask : Nat) : Bool :=
  initialStateCheck p mask ||
    BB6.Agent9LateStateClosure.check p (mask / 64) (mask % 64)

theorem stateCheck_legacy (p : PartialMachine) (mask : Nat) (h : mask < 64) :
    stateCheck p mask = initialStateCheck p mask := by
  rw [stateCheck, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  change (initialStateCheck p mask || initialStateCheck p mask) = initialStateCheck p mask
  cases initialStateCheck p mask <;> rfl

theorem stateCheck_sound (p : PartialMachine) (mask : Nat)
    (h : stateCheck p mask = true) : ∀ m, compatible p m → NeverHalts m := by
  simp only [stateCheck, Bool.or_eq_true] at h
  rcases h with h₀ | h₁
  · exact initialStateCheck_sound p mask h₀
  · exact BB6.Agent9LateStateClosure.sound p (mask / 64) (mask % 64) h₁

#print axioms stateCheck_sound
end BB6.Agent46StateClosure
