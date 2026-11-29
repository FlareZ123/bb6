import Std

namespace G16Driver

inductive Event where
  | active (carry : Nat)
  | bump (amount : Nat)
  deriving DecidableEq, Repr

def applyEvent (a : Nat) : Event → Nat
  | .active c => let r := a+c; if r % 2 = 0 then r/2+2 else (r+9)/2
  | .bump b => a+b

def cost : Event → Nat
  | .active c => c+9
  | .bump b => 2*b

def budget : List Event → Nat
  | [] => 0
  | e::es => cost e + budget es

def active : Event → Bool
  | .active _ => true
  | .bump _ => false

def run : List Event → Nat → Nat
  | [], a => a
  | e::es, a => run es (applyEvent a e)

theorem active_bound (a c : Nat) : 2 * applyEvent a (.active c) ≤ a+c+9 := by
  simp only [applyEvent]
  split <;> omega

theorem event_bound (a : Nat) (e : Event) : 2 * applyEvent a e ≤ 2*a+cost e := by
  cases e with
  | active c => have h := active_bound a c; simp [cost]; omega
  | bump b => simp [applyEvent, cost]; omega

theorem run_bound (es : List Event) (a : Nat) : 2 * run es a ≤ 2*a + budget es := by
  induction es generalizing a with
  | nil => simp [run, budget]
  | cons e es ih =>
    have h₁ := event_bound a e
    have h₂ := ih (applyEvent a e)
    simp only [run, budget]; omega

/-- At least one active input per period gives a contracting period map. -/
theorem contracting (es : List Event) (a : Nat) (h : es.any active = true) :
    2 * run es a ≤ a + budget es := by
  induction es generalizing a with
  | nil => simp at h
  | cons e es ih =>
    cases e with
    | active c =>
      have h₁ := active_bound a c
      have h₂ := run_bound es (applyEvent a (.active c))
      simp only [run,budget,cost]; omega
    | bump b =>
      have h' : es.any active = true := by simpa [active] using h
      have h₂ := ih (a+b) h'
      simp only [run,applyEvent,budget,cost]; omega

theorem bounded (es : List Event) (a : Nat) (h : es.any active = true) (ha : a ≤ budget es) :
    run es a ≤ budget es := by
  have hc := contracting es a h
  omega

theorem decreases (es : List Event) (a : Nat) (h : es.any active = true) (ha : budget es < a) :
    run es a < a := by
  have hc := contracting es a h
  omega

def orbit (es : List Event) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => run es (orbit es a n)

theorem orbit_bounded (es : List Event) (a : Nat) (h : es.any active = true) (n : Nat) :
    orbit es a n ≤ max a (budget es) := by
  induction n with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    have hc := contracting es (orbit es a n) h
    have hk : budget es ≤ max a (budget es) := Nat.le_max_right _ _
    simp only [orbit]; omega

theorem orbit_shift (es : List Event) (a i j : Nat) :
    orbit es a (i+j) = orbit es (orbit es a i) j := by
  induction j with
  | zero => simp [orbit]
  | succ j ih => simp [orbit, ih]

theorem cycle_repeat (es : List Event) (a i j : Nat)
    (h : orbit es a i = orbit es a j) (k : Nat) :
    orbit es a (i+k) = orbit es a (j+k) := by
  rw [orbit_shift, orbit_shift, h]

#print axioms contracting
#print axioms orbit_bounded
#print axioms cycle_repeat

end G16Driver
