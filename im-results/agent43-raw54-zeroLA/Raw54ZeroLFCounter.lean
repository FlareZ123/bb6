import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Raw54ZeroLFCounter

structure O where
  q : Nat
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

-- The sole unresolved slot is B1 (state 1, symbol 1).
-- A0=1RB, A1=0RC, B0=1RC, B1=---, C0=0RD, C1=1RA,
-- D0=1LD, D1=0LE, E0=0LF, E1=0LA, F0=1RA, F1=0LC.
def trans (q : Nat) (b : Bool) : Option (Nat × Bool × Bool) :=
  match q, b with
  | 0, false => some (1, true, true)
  | 0, true  => some (2, false, true)
  | 1, false => some (2, true, true)
  | 1, true  => none
  | 2, false => some (3, false, true)
  | 2, true  => some (0, true, true)
  | 3, false => some (3, true, false)
  | 3, true  => some (4, false, false)
  | 4, false => some (5, false, true)
  | 4, true  => some (0, false, false)
  | 5, false => some (0, true, true)
  | 5, true  => some (2, false, false)
  | _, _ => none

def z (c : O) (q : Nat) (write right : Bool) : O :=
  if right then
    { q := q, l := write :: c.l, r := c.r.tail }
  else
    { q := q, l := c.l.tail, r := c.l.headD false :: write :: c.r.tail }

def step (c : O) : Option O :=
  (trans c.q (c.r.headD false)).map (fun (q, write, right) => z c q write right)

def run : Nat → O → Option O
  | 0, c => some c
  | n + 1, c => (step c).bind (run n)

theorem join {n m : Nat} {a b c : O}
    (h₁ : run n a = some b) (h₂ : run m b = some c) :
    run (n + m) a = some c := by
  induction n generalizing a b c with
  | zero => simpa [run] using h₂
  | succ n ih =>
    cases hs : step a with
    | none => simp [run, hs] at h₁
    | some a' =>
      have h₁' : run n a' = some b := by simpa [run, hs] using h₁
      simpa [run, hs] using ih h₁' h₂

theorem run_prefix {n m : Nat} {a b : O}
    (h : run (n + m) a = some b) : ∃ c, run n a = some c := by
  induction n generalizing a with
  | zero => exact ⟨a, rfl⟩
  | succ n ih =>
    cases hs : step a with
    | none => simp [run, hs] at h
    | some a' =>
      obtain ⟨c, hc⟩ := ih (a := a') (by simpa [run, hs] using h)
      exact ⟨c, by simpa [run, hs] using hc⟩

def pair : Nat → List Bool
  | 0 => []
  | n + 1 => true :: false :: pair n

-- At an epoch boundary, the head is in A and the left stack is
-- (10)^n ++ 1011; the current cell is 1 and the remaining right tape is blank.
def A (n : Nat) : O :=
  { q := 0, l := pair n ++ [true, false, true, true], r := [true] }

def blank : O := { q := 0, l := [], r := [] }

theorem entry : run 13 blank = some (A 0) := by decide

-- A ten-step epoch appends one more 10 block to the left stack.
theorem epoch (n : Nat) : run 10 (A n) = some (A (n + 1)) := by
  cases n <;> simp [run, step, z, trans, A, pair, List.append_assoc]

theorem growth (n : Nat) : run (13 + 10 * n) blank = some (A n) := by
  induction n with
  | zero => simpa using entry
  | succ n ih =>
    have h := join ih (epoch n)
    convert h using 1 <;> omega

theorem never : ∀ n, ∃ c, run n blank = some c := by
  intro n
  have h := growth n
  have h' : run (n + (13 + 9 * n)) blank = some (A n) := by
    convert h using 1 <;> omega
  obtain ⟨c, hc⟩ := run_prefix h'
  exact ⟨c, hc⟩

#print axioms entry
#print axioms epoch
#print axioms growth
#print axioms never

end Raw54ZeroLFCounter
