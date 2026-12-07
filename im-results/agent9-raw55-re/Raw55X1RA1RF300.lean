import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X1RA300
open BB6Coverage BB6Coverage.Agent31Pump

/-- Literal frozen leaf X1RA_1_1RF/300; E0 is undefined. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => none
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')
inductive Digit where
  | z | a | b | c | d | e | f
  deriving DecidableEq, Repr
open Digit

def word : Digit → List Bool
  | z => w "0000"
  | a => w "0010"
  | b => w "0110"
  | c => w "1000"
  | d => w "1010"
  | e => w "1110"
  | f => w "0100"

def encode : List Digit → List Bool
  | [] => [true]
  | x::xs => word x ++ encode xs

/-- The scan crosses c digits; all other digits stop it, including
the sentinel, which grows a new digit. -/
def carry : List Digit → List Digit
  | [] => [b]
  | z::xs => c::xs
  | a::xs => d::xs
  | b::xs => e::xs
  | c::xs => b::carry xs
  | d::xs => z::xs
  | e::xs => a::xs
  | f::xs => (by exact b)::xs

-- f=0100 is turned into 1100 by a carry, which is not an allowed digit.
-- f can arise only as the leading digit (after c); never in the tail.
-- The invariant below instead separates the leading digit from the six
-- digits that can occur in the carry suffix.
def TailGood : List Digit → Prop
  | [] => True
  | x::xs => x ≠ f ∧ TailGood xs

def carryCost : List Digit → Nat
  | [] => 18
  | c::xs => 16 + carryCost xs
  | d::_ => 12
  | e::_ => 6
  | _::_ => 2

def A (L R : List Bool) : Z0 := ⟨0,w "110" ++ L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,w "110" ++ L,R⟩
def E (R : List Bool) : Z0 := ⟨4,w "100",R⟩
def packet := w "1110"

theorem forwardC (L R : List Bool) :
    run0 table 8 (A L (word c ++ R)) =
      some (A (packet ++ L) R) := by rfl

theorem backwardC (L R : List Bool) :
    run0 table 8 (C (packet ++ L) R) =
      some (C L (word b ++ R)) := by rfl

theorem carry_good (xs : List Digit) (h : TailGood xs) : TailGood (carry xs) := by
  induction xs with
  | nil => simp [carry,TailGood]
  | cons x xs ih =>
    change x ≠ f ∧ TailGood xs at h
    cases x <;> simp_all [carry,TailGood]

theorem carry_run (xs : List Digit) (h : TailGood xs) (L : List Bool) :
    run0 table (carryCost xs) (A L (encode xs)) =
      some (C L (encode (carry xs))) := by
  induction xs generalizing L with
  | nil =>
    have h0 : run0 table 10 (A L [true]) = some (C (packet ++ L) [true]) := by rfl
    have h1 := backwardC L [true]
    exact join0 h0 h1
  | cons x xs ih =>
    change x ≠ f ∧ TailGood xs at h
    cases x with
    | z => rfl
    | a => rfl
    | b => rfl
    | c =>
      have h0 := forwardC L (encode xs)
      have h1 := ih h.2 (packet ++ L)
      have h2 := backwardC L (encode (carry xs))
      have hh := join0 (join0 h0 h1) h2
      change run0 table (16 + carryCost xs) (A L (word c ++ encode xs)) =
        some (C L (word b ++ encode (carry xs)))
      rw [show 16 + carryCost xs = 8 + carryCost xs + 8 by omega]
      exact hh
    | d => rfl
    | e => rfl
    | f => exact False.elim (h.1 rfl)

def next : Digit → List Digit → Digit × List Digit
  | z,xs => (b,carry xs)
  | a,xs => (z,xs)
  | b,xs => (a,xs)
  | c,xs => (f,xs)
  | d,xs => (b,xs)
  | e,xs => (z,xs)
  | f,xs => (z,xs)

def stepCost : Digit → List Digit → Nat
  | z,xs => 20 + carryCost xs
  | a,_ => 16
  | e,_ => 14
  | _,_ => 10

def cfg (s : Digit × List Digit) : Z0 :=
  E (encode (s.1::s.2))

theorem next_good (s : Digit × List Digit) (h : TailGood s.2) :
    TailGood (next s.1 s.2).2 := by
  rcases s with ⟨x,xs⟩
  cases x <;> simp_all [next,carry_good]

theorem step_positive (x : Digit) (xs : List Digit) :
    0 < stepCost x xs := by cases x <;> simp [stepCost] <;> omega

theorem step_run (s : Digit × List Digit) (h : TailGood s.2) :
    run0 table (stepCost s.1 s.2) (cfg s) =
      some (cfg (next s.1 s.2)) := by
  rcases s with ⟨x,xs⟩
  cases x with
  | z =>
    have h0 : run0 table 8 (E (word z ++ encode xs)) =
      some (A (w "1100") (encode xs)) := by rfl
    have h1 := carry_run xs h (w "1100")
    have h2 : run0 table 12 (C (w "1100") (encode (carry xs))) =
      some (E (word b ++ encode (carry xs))) := by rfl
    have hh := join0 (join0 h0 h1) h2
    change run0 table (20 + carryCost xs) (E (word z ++ encode xs)) =
      some (E (word b ++ encode (carry xs)))
    rw [show 20 + carryCost xs = 8 + carryCost xs + 12 by omega]
    exact hh
  | a => rfl
  | b => rfl
  | c => rfl
  | d => rfl
  | e => rfl
  | f => rfl

def state : Nat → Digit × List Digit
  | 0 => (b,[b])
  | n+1 => next (state n).1 (state n).2

theorem state_good (n : Nat) : TailGood (state n).2 := by
  induction n with
  | zero => simp [state,TailGood]
  | succ n ih => exact next_good (state n) ih

def family (n : Nat) := cfg (state n)
def cost (n : Nat) := stepCost (state n).1 (state n).2

theorem first : run0 table 124 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) :=
  step_run (state n) (state_good n)

open BB6Coverage.FAR BB6.Agent13BlankDelay
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 124 cost first
    (fun n => step_positive (state n).1 (state n).2) growth m hm

#print axioms carry_run
#print axioms growth
#print axioms never
end BB6.Agent25Raw55X1RA300
