import H1142LeftSweep

set_option maxHeartbeats 0
namespace BB6.Agent6H1142
open BB6Coverage BB6Coverage.Agent31Pump

theorem section_rightStart (u v : List Bool) :
    nextSection (cfg 2 (false::false::u) (false::false::false::v)) =
    ⟨5,cfg 2 (false::true::true::false::true::u) v⟩ := by rfl

theorem section_rightPair (u v : List Bool) :
    nextSection (cfg 2 (false::true::true::false::true::u)
      (false::true::false::true::false::true::false::true::v)) =
    ⟨13,cfg 2 (false::false::true::false::false::true::false::true::u)
      (false::false::false::false::true::v)⟩ := by rfl

theorem run_rightStart (u v : List Bool) :
    run0 p 5 (cfg 2 (false::false::u) (false::false::false::v)) =
    some (cfg 2 (false::true::true::false::true::u) v) := by
  have h := (section_cert (cfg 2 (false::false::u) (false::false::false::v)) ⟨rfl,rfl⟩).1
  rw [section_rightStart] at h
  exact h

theorem run_rightPair (u v : List Bool) :
    run0 p 13 (cfg 2 (false::true::true::false::true::u)
      (false::true::false::true::false::true::false::true::v)) =
    some (cfg 2 (false::false::true::false::false::true::false::true::u)
      (false::false::false::false::true::v)) := by
  have h := (section_cert (cfg 2 (false::true::true::false::true::u)
    (false::true::false::true::false::true::false::true::v)) ⟨rfl,rfl⟩).1
  rw [section_rightPair] at h
  exact h

/-- A two-section rightward macro consumes exactly three alternating
    pairs behind four zeros and preserves the four-zero barrier. -/
theorem run_rightTriple (u v : List Bool) :
    run0 p 18 (cfg 2 (false::false::u)
      (false::false::false::false::true::false::true::false::true::false::true::v)) =
    some (cfg 2 (false::false::true::false::false::true::false::true::u)
      (false::false::false::false::true::v)) := by
  exact join0 (run_rightStart u (false::true::false::true::false::true::false::true::v))
    (run_rightPair u v)

/-- The suffix following the first one, consisting of k groups of 010101. -/
def alternateTail : Nat → List Bool → List Bool
  | 0, v => v
  | k+1, v => false::true::false::true::false::true::alternateTail k v

/-- The output behind the near left zero, in nearest-first order. -/
def rightOutput : Nat → List Bool → List Bool
  | 0, u => u
  | k+1, u => rightOutput k (true::false::false::true::false::true::u)

/-- Unbounded rightward streaming of alternating pairs: 18 primitive
    transitions per six-bit block, uniformly in both untouched tails. -/
theorem run_rightTriples (k : Nat) (u v : List Bool) :
    run0 p (18*k) (cfg 2 (false::false::u)
      (false::false::false::false::true::alternateTail k v)) =
    some (cfg 2 (false::false::rightOutput k u)
      (false::false::false::false::true::v)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (18*k) 18]
    exact join0 (run_rightTriple u (alternateTail k v))
      (ih (true::false::false::true::false::true::u))

#print axioms run_rightTriple
#print axioms run_rightTriples
end BB6.Agent6H1142
