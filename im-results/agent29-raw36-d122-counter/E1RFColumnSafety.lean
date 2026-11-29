import Std

/-! Exact all-time safety of the D122 E1-hole digit transducer.

The sole undefined entry is signal b on digit two. Inert signal d leaves
both the digit and the active-stream phase unchanged. No finite-time cutoff
is used: a finite local invariant is iterated first over time within a
column, then over all columns of the grid. The physical-machine bridge is
separate. -/
namespace BB6.Agent18E1RFColumn

inductive Digit where
  | zero | one | two
  deriving DecidableEq, Repr

inductive Signal where
  | a | b | c | d
  deriving DecidableEq, Repr

inductive Phase where
  | allA | bcB | bcC | caC | caA | acbA | acbC | acbB
  deriving DecidableEq, Repr

/-- Totalization at the sole undefined entry; every use of this entry is
    excluded by `grid_safe`. -/
def delta : Signal → Digit → Digit × Signal
  | .a, .zero => (.one, .d)
  | .a, .one => (.two, .b)
  | .a, .two => (.one, .c)
  | .b, .zero => (.one, .d)
  | .b, .one => (.zero, .d)
  | .b, .two => (.zero, .d)
  | .c, .zero => (.zero, .a)
  | .c, .one => (.one, .c)
  | .c, .two => (.zero, .d)
  | .d, x => (x, .d)

def safe (s : Signal) (x : Digit) : Prop := s ≠ .b ∨ x ≠ .two

def expect : Phase → Signal
  | .allA | .caA | .acbA => .a
  | .bcB | .acbB => .b
  | .bcC | .caC | .acbC => .c

def next : Phase → Phase
  | .allA => .allA
  | .bcB => .bcC
  | .bcC => .bcB
  | .caC => .caA
  | .caA => .caC
  | .acbA => .acbC
  | .acbC => .acbB
  | .acbB => .acbC

def allowed (p : Phase) (s : Signal) : Prop := s = .d ∨ s = expect p

def advance (p : Phase) (s : Signal) : Phase := if s = .d then p else next p

/-- These are the exact reachable active-event triples for the four
    column transformations a*→(bc)*→(ca)*→a(cb)*→(ca)*. -/
def inv : Digit → Phase → Phase → Bool
  | .zero, .allA, .bcB => true
  | .one, .allA, .bcB => true
  | .two, .allA, .bcC => true
  | .zero, .bcB, .caC => true
  | .one, .bcC, .caC => true
  | .one, .bcB, .caA => true
  | .zero, .bcC, .caA => true
  | .zero, .caC, .acbA => true
  | .zero, .caA, .acbC => true
  | .one, .caC, .acbC => true
  | .one, .caA, .acbB => true
  | .two, .caC, .acbC => true
  | .zero, .acbA, .caC => true
  | .one, .acbC, .caC => true
  | .one, .acbB, .caA => true
  | .zero, .acbC, .caA => true
  | .zero, .acbB, .caC => true
  | _, _, _ => false

theorem inv_step (x : Digit) (p q : Phase) (s : Signal)
    (hi : inv x p q = true) (hs : allowed p s) :
    safe s x ∧ allowed q (delta s x).2 ∧
      inv (delta s x).1 (advance p s) (advance q (delta s x).2) = true := by
  rcases hs with rfl | rfl
  · simp [safe, allowed, delta, advance, hi]
  · cases x <;> cases p <;> cases q <;>
      simp_all [inv, safe, allowed, delta, expect, advance, next]

inductive Kind where
  | allA | bc | ca | acb
  deriving DecidableEq, Repr

def start : Kind → Phase
  | .allA => .allA
  | .bc => .bcB
  | .ca => .caC
  | .acb => .acbA

def successor : Kind → Kind
  | .allA => .bc
  | .bc => .ca
  | .ca => .acb
  | .acb => .ca

theorem inv_initial (k : Kind) : inv .zero (start k) (start (successor k)) = true := by
  cases k <;> rfl

/-- A stream adheres to a phase if deletion of inert events yields a
    prefix of the indicated periodic stream. Infinitely many active
    events are not needed for safety. -/
def phaseAt (input : Nat → Signal) (p : Phase) : Nat → Phase
  | 0 => p
  | n+1 => advance (phaseAt input p n) (input n)

def adheres (input : Nat → Signal) (p : Phase) : Prop :=
  ∀ n, allowed (phaseAt input p n) (input n)

def colDigit (input : Nat → Signal) : Nat → Digit
  | 0 => .zero
  | n+1 => (delta (input n) (colDigit input n)).1

def colOutput (input : Nat → Signal) (n : Nat) : Signal :=
  (delta (input n) (colDigit input n)).2

theorem column_inv (input : Nat → Signal) (k : Kind)
    (h : adheres input (start k)) (n : Nat) :
    inv (colDigit input n) (phaseAt input (start k) n)
      (phaseAt (colOutput input) (start (successor k)) n) = true := by
  induction n with
  | zero => exact inv_initial k
  | succ n ih =>
    exact (inv_step _ _ _ _ ih (h n)).2.2

theorem column_transfer (input : Nat → Signal) (k : Kind)
    (h : adheres input (start k)) :
    (∀ n, safe (input n) (colDigit input n)) ∧
      adheres (colOutput input) (start (successor k)) := by
  constructor
  · intro n
    exact (inv_step _ _ _ _ (column_inv input k h n) (h n)).1
  · intro n
    exact (inv_step _ _ _ _ (column_inv input k h n) (h n)).2.1

/-- Causal row evaluation, initially all zeros. -/
def rowSignal (row : Nat → Digit) : Nat → Signal
  | 0 => .a
  | j+1 => (delta (rowSignal row j) (row j)).2

def nextRow (row : Nat → Digit) (j : Nat) : Digit :=
  (delta (rowSignal row j) (row j)).1

def grid : Nat → Nat → Digit
  | 0 => fun _ => .zero
  | n+1 => nextRow (grid n)

def signal (n j : Nat) : Signal := rowSignal (grid n) j

def columnKind : Nat → Kind
  | 0 => .allA
  | j+1 => successor (columnKind j)

theorem grid_column (j n : Nat) :
    grid n j = colDigit (fun t => signal t j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (delta (signal n j) (grid n j)).1 =
      (delta (signal n j) (colDigit (fun t => signal t j) n)).1
    rw [ih]

theorem grid_output (j : Nat) :
    (fun n => signal n (j+1)) = colOutput (fun n => signal n j) := by
  funext n
  change (delta (signal n j) (grid n j)).2 =
    (delta (signal n j) (colDigit (fun t => signal t j) n)).2
  rw [grid_column]

theorem initial_phase (n : Nat) : phaseAt (fun _ => Signal.a) .allA n = .allA := by
  induction n with
  | zero => rfl
  | succ n ih => simp [phaseAt, ih, advance, next]

theorem grid_adheres (j : Nat) : adheres (fun n => signal n j) (start (columnKind j)) := by
  induction j with
  | zero =>
    intro n
    change allowed (phaseAt (fun _ => Signal.a) .allA n) .a
    rw [initial_phase]
    exact Or.inr rfl
  | succ j ih =>
    rw [grid_output]
    exact (column_transfer _ _ ih).2

/-- Every cell of every row of the transducer computation is defined. -/
theorem grid_safe (n j : Nat) : safe (signal n j) (grid n j) := by
  rw [grid_column j n]
  exact (column_transfer _ _ (grid_adheres j)).1 n

/-- Tail property ensuring that each synchronous row has a finite active
    scan and represents a finitely supported physical tape. -/
def finiteSupport (row : Nat → Digit) : Prop := ∃ k, ∀ j, k ≤ j → row j = .zero

theorem zero_tail_two (row : Nat → Digit) (k : Nat)
    (h : ∀ j, k ≤ j → row j = .zero) : rowSignal row (k+2) = .d := by
  have hk := h k (by omega)
  have hk1 := h (k+1) (by omega)
  change (delta (delta (rowSignal row k) (row k)).2 (row (k+1))).2 = .d
  rw [hk, hk1]
  cases rowSignal row k <;> rfl

theorem inert_forever (row : Nat → Digit) (k : Nat)
    (h : rowSignal row k = .d) (j : Nat) (hj : k ≤ j) : rowSignal row j = .d := by
  induction j with
  | zero =>
    have hk : k = 0 := by omega
    simpa [hk] using h
  | succ j ih =>
    by_cases he : k = j+1
    · simpa [he] using h
    · have hprev : k ≤ j := by omega
      change (delta (rowSignal row j) (row j)).2 = .d
      rw [ih hprev]
      rfl

theorem nextRow_finite (row : Nat → Digit) (h : finiteSupport row) : finiteSupport (nextRow row) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+2, ?_⟩
  intro j hj
  unfold nextRow
  rw [inert_forever row (k+2) (zero_tail_two row k hk) j hj, hk j (by omega)]
  rfl

theorem grid_finite (n : Nat) : finiteSupport (grid n) := by
  induction n with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ n ih => exact nextRow_finite _ ih

/-- Strong row-level formulation: all entries safe and some finite cutoff
    beyond which both digits are zero and the signal is inert. -/
theorem row_total (n : Nat) :
    (∀ j, safe (signal n j) (grid n j)) ∧
    ∃ k, ∀ j, k ≤ j → grid n j = .zero ∧ signal n j = .d := by
  refine ⟨grid_safe n, ?_⟩
  obtain ⟨k,hk⟩ := grid_finite n
  refine ⟨k+2, fun j hj => ⟨hk j (by omega), ?_⟩⟩
  exact inert_forever (grid n) (k+2) (zero_tail_two _ _ hk) j hj

#print axioms grid_safe
#print axioms grid_finite
#print axioms row_total
end BB6.Agent18E1RFColumn
