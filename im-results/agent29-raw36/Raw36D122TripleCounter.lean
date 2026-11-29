import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29Raw36D122TripleCounter
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true  => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true  => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none

def enc : List Bool → List Bool
  | [] => []
  | b::xs => b::b::b::enc xs

def atD (k : Nat) (xs : List Bool) : Z0 :=
  ⟨3, rep [false,false,false] k ++ [true,true], enc xs⟩

def atE (k : Nat) (xs : List Bool) : Z0 :=
  ⟨4, (enc xs).headD false :: (rep [false,false,false] k ++ [true,true]),
      (enc xs).tail⟩

theorem entry : run0 table 13 ⟨0,[],[]⟩ = some (atD 0 [true]) := by rfl

theorem d_start (xs : List Bool) :
    run0 table 1 (atD 0 xs) = some (atE 0 xs) := by rfl

theorem e_one (k : Nat) (xs : List Bool) :
    run0 table 3 (atE k (true::xs)) = some (atE (k+1) xs) := by rfl

theorem e_zero (k : Nat) (xs : List Bool) :
    run0 table 7 (atE k (false::xs)) = some (atD k (true::xs)) := by rfl

theorem e_nil (k : Nat) :
    run0 table 7 (atE k []) = some (atD k [true]) := by rfl

theorem d_reset (k : Nat) (xs : List Bool) :
    run0 table 3 (atD (k+1) xs) = some (atD k (false::xs)) := by rfl

def prependZeros : Nat → List Bool → List Bool
  | 0, xs => xs
  | k+1, xs => prependZeros k (false::xs)

def increment : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::increment xs

def carryCount : List Bool → Nat
  | [] => 0
  | false::_ => 0
  | true::xs => carryCount xs + 1

theorem reset_all (k : Nat) (xs : List Bool) :
    run0 table (3*k) (atD k xs) =
      some (atD 0 (prependZeros k xs)) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1) = 3+3*k by omega]
    exact join0 (d_reset k xs) (ih (false::xs))

theorem carry_return (xs : List Bool) (k : Nat) :
    run0 table (7+3*k+6*carryCount xs) (atE k xs) =
      some (atD 0 (prependZeros k (increment xs))) := by
  induction xs generalizing k with
  | nil =>
    rw [show 7+3*k+6*carryCount [] = 7+3*k by rfl]
    exact join0 (e_nil k) (reset_all k [true])
  | cons b xs ih =>
    cases b with
    | false =>
      rw [show 7+3*k+6*carryCount (false::xs) = 7+3*k by rfl]
      exact join0 (e_zero k xs) (reset_all k (true::xs))
    | true =>
      rw [show 7+3*k+6*carryCount (true::xs) =
          3+(7+3*(k+1)+6*carryCount xs) by simp only [carryCount]; omega]
      exact join0 (e_one k xs) (ih (k+1))

theorem counter_step (xs : List Bool) :
    run0 table (8+6*carryCount xs) (atD 0 xs) =
      some (atD 0 (increment xs)) := by
  rw [show 8+6*carryCount xs = 1+(7+3*0+6*carryCount xs) by omega]
  exact join0 (d_start xs) (carry_return xs 0)

def digits : Nat → List Bool
  | 0 => [true]
  | n+1 => increment (digits n)

def family (n : Nat) : Z0 := atD 0 (digits n)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 13 (fun n => 8+6*carryCount (digits n))
    entry (by intro n; omega)
    (by intro n; exact counter_step (digits n)) m hm

#print axioms entry
#print axioms e_one
#print axioms e_zero
#print axioms e_nil
#print axioms d_reset
#print axioms counter_step
#print axioms never
end BB6.Agent29Raw36D122TripleCounter
