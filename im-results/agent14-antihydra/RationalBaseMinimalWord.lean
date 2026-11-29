import Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent14AntihydraMinimalWord

/-- The floor-3/2 orbit from the Antihydra reduction. -/
def a (n : Nat) : Nat := Nat.rec 8 (fun _ x => x + x / 2) n

/-- Shift by one: this is the ceiling-3/2 orbit starting at 7. -/
def d (n : Nat) : Nat := a n - 1

/-- The rational-base 3/2 minimal-word digit appended at step n. -/
def w (n : Nat) : Nat := d n % 2

/-- Number of 1s in the first n minimal-word digits. -/
def ones : Nat → Nat
  | 0 => 0
  | n + 1 => ones n + w n

/-- The zero-based Antihydra credit: +2 for even a_n, -1 for odd a_n. -/
def balance : Nat → Int
  | 0 => 0
  | n + 1 => if a n % 2 = 0 then balance n + 2 else balance n - 1

theorem a_step (n : Nat) : a (n + 1) = a n + a n / 2 := rfl

theorem a_pos (n : Nat) : 1 ≤ a n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [a_step]
      omega

theorem a_ge8 (n : Nat) : 8 ≤ a n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [a_step]
      omega

theorem d_ge7 (n : Nat) : 7 ≤ d n := by
  unfold d
  have h := a_ge8 n
  omega

theorem d_ge5 (n : Nat) : 5 ≤ d n := by
  have h := d_ge7 n
  omega

theorem d_step (n : Nat) : d (n + 1) = (3 * d n + 1) / 2 := by
  unfold d
  rw [a_step]
  have hp := a_pos n
  omega

theorem d_step_ceil (n : Nat) :
    d (n + 1) = d n + (d n + 1) / 2 := by
  rw [d_step]
  omega

theorem w_lt_two (n : Nat) : w n < 2 := Nat.mod_lt _ (by decide)

/-- The minimal digit is the parity of the current integer. -/
theorem w_eq_a_complement (n : Nat) : w n + a n % 2 = 1 := by
  unfold w d
  have hp := a_pos n
  have hm := Nat.mod_add_div (a n) 2
  omega

/-- From integer x, the smallest digit making (3*x+digit)/2 integral
    is x%2. -/
def appendValue (x digit : Nat) : Nat := (3 * x + digit) / 2

theorem append_integral_iff (x digit : Nat) :
    (3 * x + digit) % 2 = 0 ↔ digit % 2 = x % 2 := by
  omega

theorem append_minimal_digit (x : Nat) :
    appendValue x (x % 2) = (3 * x + x % 2) / 2 := rfl

theorem append_minimal_le (x digit : Nat)
    (hd : digit ≤ 2) (hi : (3 * x + digit) % 2 = 0) :
    x % 2 ≤ digit := by
  have h := (append_integral_iff x digit).mp hi
  omega

theorem d_append_minimal (n : Nat) :
    d (n + 1) = appendValue (d n) (w n) := by
  rw [d_step]
  unfold appendValue w
  have h := Nat.mod_lt (d n) (by decide : 0 < 2)
  omega

/-- Evaluate a finite rational-base 3/2 digit word by appending digits. -/
def evalWord (digits : List Nat) : Nat := digits.foldl appendValue 0

theorem evalWord_append (digits : List Nat) (digit : Nat) :
    evalWord (digits ++ [digit]) = appendValue (evalWord digits) digit := by
  simp [evalWord, List.foldl_append]

/-- Seed 2122 is the canonical base-3/2 expansion of 7. -/
def prefixDigits : Nat → List Nat
  | 0 => [2, 1, 2, 2]
  | n + 1 => prefixDigits n ++ [w n]

theorem seed_2122_value : evalWord [2, 1, 2, 2] = 7 := by decide

/-- Every prefix of the Antihydra parity word evaluates to the corresponding
    ceiling-3/2 orbit value. -/
theorem prefix_value (n : Nat) : evalWord (prefixDigits n) = d n := by
  induction n with
  | zero => exact seed_2122_value
  | succ n ih =>
      rw [prefixDigits, evalWord_append, ih, d_append_minimal]

/-- The credit is 3 times the minimal-word prefix weight, minus its length. -/
theorem balance_as_minimal_word (n : Nat) :
    balance n = Int.ofNat (3 * ones n) - Int.ofNat n := by
  induction n with
  | zero => simp [balance, ones]
  | succ n ih =>
      by_cases he : a n % 2 = 0
      · have hw : w n = 1 := by
          have h := w_eq_a_complement n
          omega
        simp [balance, ones, he, hw, ih]
        omega
      · have ho : a n % 2 = 1 := by omega
        have hw : w n = 0 := by
          have h := w_eq_a_complement n
          omega
        simp [balance, ones, ho, hw, ih]
        omega

/-- The Aiter credit is zero exactly at one-third prefix weight. -/
theorem balance_eq_zero_iff (n : Nat) :
    balance n = 0 ↔ 3 * ones n = n := by
  constructor
  · intro h
    have hb := balance_as_minimal_word n
    rw [hb] at h
    have hI : Int.ofNat (3 * ones n) = Int.ofNat n := by omega
    exact Int.ofNat.inj hI
  · intro h
    have hI : Int.ofNat (3 * ones n) = Int.ofNat n := congrArg Int.ofNat h
    rw [balance_as_minimal_word]
    omega

/-- Exact prefix-weight condition for the zero-based credit reaching -1. -/
theorem balance_eq_neg_one_iff (n : Nat) :
    balance n = -1 ↔ 3 * ones n + 1 = n := by
  constructor
  · intro h
    have hI : Int.ofNat (3 * ones n) + 1 = Int.ofNat n := by
      have hb := balance_as_minimal_word n
      rw [hb] at h
      omega
    have hN : Int.ofNat (3 * ones n + 1) = Int.ofNat n := by
      simpa [Int.ofNat_eq_natCast, Int.natCast_add] using hI
    exact Int.ofNat.inj hN
  · intro h
    have hI : Int.ofNat (3 * ones n) + 1 = Int.ofNat n := by
      have h' := congrArg Int.ofNat h
      simpa [Int.ofNat_eq_natCast, Int.natCast_add] using h'
    rw [balance_as_minimal_word]
    omega

/-- A local -1 index is 1 modulo three. -/
theorem balance_neg_one_mod_three (n : Nat) (h : balance n = -1) :
    n % 3 = 1 := by
  have hc := (balance_eq_neg_one_iff n).mp h
  omega

/-- The exact number of 1s at a local -1 index. -/
theorem ones_at_balance_neg_one (n : Nat) (h : balance n = -1) :
    ones n = (n - 1) / 3 := by
  have hc := (balance_eq_neg_one_iff n).mp h
  omega

/-- The next minimal-word digit is zero exactly when the original a_n is odd. -/
theorem w_zero_iff_a_odd (n : Nat) :
    w n = 0 ↔ a n % 2 = 1 := by
  have h := w_eq_a_complement n
  omega

/-- The one-step-ahead -1 predicate is exactly the Aiter zero-credit state
    with its current (zero) minimal-word digit. -/
theorem haltPredicate_iff_Aiter (n : Nat) :
    (balance (n + 1) = -1 ∧ w n = 0) ↔ balance n = 0 ∧ w n = 0 := by
  constructor
  · intro h
    have hw := (w_zero_iff_a_odd n).mp h.2
    have hs : balance (n + 1) = balance n - 1 := by simp [balance, hw]
    rw [hs] at h
    constructor <;> omega
  · intro h
    have hw := (w_zero_iff_a_odd n).mp h.2
    have hs : balance (n + 1) = balance n - 1 := by simp [balance, hw]
    exact ⟨by rw [hs, h.1]; omega, h.2⟩

/-- Exact arithmetic halt predicate in the Aiter indexing.  The local
    zero-based credit has processed the current zero digit as well, so it is
    evaluated at n+1. -/
def haltPredicate (n : Nat) : Prop := balance (n + 1) = -1 ∧ w n = 0

theorem haltPredicate_iff (n : Nat) :
    haltPredicate n ↔
      n % 3 = 0 ∧ 3 * ones n = n ∧ w n = 0 := by
  change (balance (n + 1) = -1 ∧ w n = 0) ↔ _
  rw [haltPredicate_iff_Aiter, balance_eq_zero_iff]
  constructor
  · intro h
    exact ⟨by omega, h.1, h.2⟩
  · intro h
    exact ⟨h.2.1, h.2.2⟩

/-- If the machine never reaches its halt predicate, its credit is
    nonnegative at every prefix.  The only negative transition is the
    odd-a step from credit zero, which is exactly haltPredicate. -/
theorem balance_nonnegative_of_no_halt
    (h : ∀ n, ¬ haltPredicate n) : ∀ n, 0 ≤ balance n := by
  intro n
  induction n with
  | zero => simp [balance]
  | succ n ih =>
      by_cases he : a n % 2 = 0
      · have hs : balance (n + 1) = balance n + 2 := by
          simp [balance, he]
        rw [hs]
        omega
      · have ho : a n % 2 = 1 := by omega
        have hs : balance (n + 1) = balance n - 1 := by
          simp [balance, ho]
        have hnot : balance n ≠ 0 := by
          intro hz
          apply h n
          change balance (n + 1) = -1 ∧ w n = 0
          constructor
          · rw [hs, hz]
            omega
          · have hw := w_eq_a_complement n
            rw [ho] at hw
            omega
        have hpos : 1 ≤ balance n := by omega
        rw [hs]
        omega

/-- Exact nonhalting criterion: the minimal-word prefix must contain at
    least one 1 for every three processed digits.  This is equivalent to
    nonnegative Aiter credit at every prefix, not merely an asymptotic
    frequency statement. -/
theorem no_halt_iff_prefix_weight :
    (∀ n, ¬ haltPredicate n) ↔ ∀ n, n ≤ 3 * ones n := by
  constructor
  · intro h n
    have hb := balance_nonnegative_of_no_halt h n
    rw [balance_as_minimal_word] at hb
    have hb' : 0 ≤ (3 : Int) * (ones n : Int) - (n : Int) := by
      simpa using hb
    omega
  · intro h n hn
    change balance (n + 1) = -1 ∧ w n = 0 at hn
    have hneg : balance (n + 1) = -1 := hn.1
    have hprefix := h (n + 1)
    rw [balance_as_minimal_word] at hneg
    have hneg' : (3 : Int) * (ones (n + 1) : Int) - (n + 1 : Int) = -1 := by
      simpa using hneg
    omega

/-- The four possible halt indices below 13 are excluded exactly. -/
theorem no_halt_before_13 (n : Nat) (hn : n < 13) : ¬ haltPredicate n := by
  intro h
  have hh := (haltPredicate_iff n).mp h
  have hc : n = 0 ∨ n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12 := by omega
  rcases hc with h0 | h3 | h6 | h9 | h12
  · subst n
    simp [ones, w, d, a] at hh
  · subst n
    simp [ones, w, d, a] at hh
  · subst n
    simp [ones, w, d, a] at hh
  · subst n
    simp [ones, w, d, a] at hh
  · subst n
    simp [ones, w, d, a] at hh

#print axioms d_step
#print axioms d_ge7
#print axioms append_integral_iff
#print axioms prefix_value
#print axioms balance_as_minimal_word
#print axioms balance_eq_zero_iff
#print axioms balance_eq_neg_one_iff
#print axioms haltPredicate_iff_Aiter
#print axioms haltPredicate_iff
#print axioms balance_nonnegative_of_no_halt
#print axioms no_halt_iff_prefix_weight
#print axioms no_halt_before_13

end BB6.Agent14AntihydraMinimalWord
