import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent14Antihydra

/-- The integer orbit in the published Antihydra reduction, starting at 8. -/
def a (n : Nat) : Nat :=
  Nat.rec 8 (fun _ x => x + x / 2) n

/-- The accumulated even/odd balance: +2 on even terms and -1 on odd terms. -/
def balance : Nat → Int
  | 0 => 0
  | n + 1 => if a n % 2 = 0 then balance n + 2 else balance n - 1

/-- Number of odd terms among a_0,...,a_(n-1). -/
def oddCount : Nat → Nat
  | 0 => 0
  | n + 1 => oddCount n + (if a n % 2 = 1 then 1 else 0)

theorem a_step (n : Nat) :
    a (n + 1) = a n + a n / 2 := rfl

/-- The balance is exactly twice the number of evens minus the number of odds. -/
theorem balance_formula (n : Nat) :
    balance n = Int.ofNat (2 * n) - Int.ofNat (3 * oddCount n) := by
  induction n with
  | zero => simp [balance, oddCount]
  | succ n ih =>
      by_cases he : a n % 2 = 0
      · have ho : a n % 2 ≠ 1 := by omega
        simp [balance, oddCount, he, ih]
        omega
      · have ho : a n % 2 = 1 := by omega
        simp [balance, oddCount, ho, ih]
        omega

/-- Antihydra halts exactly when the odd count reaches the 2/3 threshold. -/
theorem halts_iff_balance_condition (n : Nat) :
    balance n = -1 ↔ 3 * oddCount n = 2 * n + 1 := by
  rw [balance_formula]
  constructor
  · intro h
    have hcast : Int.ofNat (2 * n + 1) = Int.ofNat (3 * oddCount n) := by omega
    have hnat : 2 * n + 1 = 3 * oddCount n := Int.ofNat.inj hcast
    omega
  · intro h
    have hcast : Int.ofNat (3 * oddCount n) = Int.ofNat (2 * n + 1) :=
      congrArg Int.ofNat h
    omega

/-- Any first halting index must be congruent to 1 modulo 3. -/
theorem halt_index_mod_three (n : Nat) (h : balance n = -1) :
    n % 3 = 1 := by
  have hc := (halts_iff_balance_condition n).mp h
  omega

/-- At a halting index, the odd-term count is forced exactly. -/
theorem odd_count_at_halt (n : Nat) (h : balance n = -1) :
    oddCount n = (2 * n + 1) / 3 := by
  have hc := (halts_iff_balance_condition n).mp h
  omega

/-- One-step arithmetic identity for the 3/2 recurrence. -/
theorem a_step_identity (n : Nat) :
    2 * a (n + 1) + a n % 2 = 3 * a n := by
  rw [a_step]
  have hd := Nat.mod_add_div (a n) 2
  omega

/-- The next term modulo 3 records the current term's parity. -/
theorem a_next_mod_three (n : Nat) :
    a (n + 1) % 3 = a n % 2 := by
  rw [a_step]
  have hd := Nat.mod_add_div (a n) 2
  omega

#print axioms balance_formula
#print axioms halts_iff_balance_condition
#print axioms halt_index_mod_three
#print axioms odd_count_at_halt
#print axioms a_step_identity
#print axioms a_next_mod_three

end BB6.Agent14Antihydra
