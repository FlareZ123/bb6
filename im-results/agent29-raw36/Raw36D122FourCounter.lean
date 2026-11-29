import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122FourCounter
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | v0 | v1 | v2 | v3

def table_v0 : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => none
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def table_v1 : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => none
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def table_v2 : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def table_v3 : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def table : Variant → PartialMachine
  | .v0 => table_v0
  | .v1 => table_v1
  | .v2 => table_v2
  | .v3 => table_v3

def Z4 (k : Nat) : List Bool := rep [false,false,false,false] k

def enc : List Bool → List Bool
  | [] => []
  | b::xs => b::b::b::b::enc xs

theorem z4_comm (k : Nat) (R : List Bool) :
    Z4 k ++ false::R = false::(Z4 k++R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Z4,rep,List.cons_append,List.nil_append] at *
    rw [ih]

def G (k : Nat) (R : List Bool) : Z0 :=
  ⟨2,[false,true,false,true] ++ (false::(Z4 k ++ [true,true])),R⟩

def F (k : Nat) (R : List Bool) : Z0 :=
  ⟨5,true::([false,false,false,false,false] ++ Z4 k ++ [true,true]),R⟩

def enterCost : Variant → Nat
  | .v3 => 102
  | _ => 82

def scanCost : Variant → Nat
  | .v3 => 33
  | _ => 27

def finishCost : Variant → Nat
  | .v3 => 7
  | _ => 5

def resetPreCost : Variant → Nat
  | .v3 => 18
  | _ => 14

def resetTailCost : Variant → Nat
  | .v3 => 22
  | _ => 18

theorem entry (v : Variant) :
    run0 (table v) (enterCost v) ⟨0,[],[]⟩ = some (G 0 (false::enc [true])) := by
  cases v <;> rfl

theorem scan_start (v : Variant) (R : List Bool) :
    run0 (table v) (scanCost v) (G 0 (false::R)) = some (F 0 R) := by
  cases v <;> rfl

theorem carry_more (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) 4 (F k ([true,true,true,true]++R)) = some (F (k+1) R) := by
  cases v <;> rfl

theorem carry_nil (v : Variant) (k : Nat) :
    run0 (table v) (finishCost v) (F k []) = some (G (k+1) []) := by
  cases v <;> rfl

theorem carry_zero (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (finishCost v) (F k ([false,false,false,false]++R)) =
      some (G (k+1) (false::R)) := by
  cases v <;> rfl

def count : List Bool → Nat
  | [] => 0
  | false::_ => 0
  | true::xs => count xs+1

def rest : List Bool → List Bool
  | [] => []
  | false::xs => xs
  | true::xs => rest xs

def suffix : List Bool → List Bool
  | [] => []
  | false::xs => false::enc xs
  | true::xs => suffix xs

theorem carry_all (v : Variant) (xs : List Bool) (k : Nat) :
    run0 (table v) (4*count xs+finishCost v) (F k (enc xs)) =
      some (G (k+count xs+1) (suffix xs)) := by
  induction xs generalizing k with
  | nil => simpa [count,enc,suffix] using carry_nil v k
  | cons b xs ih =>
    cases b with
    | false => simpa [count,enc,suffix] using carry_zero v k (enc xs)
    | true =>
      rw [show 4*count (true::xs)+finishCost v = 4+(4*count xs+finishCost v) by simp only [count]; omega]
      rw [show k+count (true::xs)+1=(k+1)+count xs+1 by simp only [count]; omega]
      exact join0 (carry_more v k (enc xs)) (ih (k+1))

def D (k : Nat) (R : List Bool) : Z0 :=
  ⟨3,[false,false,false,false,false] ++ Z4 k ++ [true,true],
    [false,true,true,true,true]++R⟩

theorem reset_pre_nil (v : Variant) (k : Nat) :
    run0 (table v) (resetPreCost v) (G (k+1) []) = some (D k []) := by
  cases v <;> rfl

theorem reset_pre_cons (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (resetPreCost v) (G (k+1) (false::R)) = some (D k R) := by
  cases v <;> rfl

theorem d_one (v : Variant) (L R : List Bool) :
    run0 (table v) 4 ⟨3,[false,false,false,false]++L,R⟩ =
      some ⟨3,L,[false,false,false,false]++R⟩ := by
  cases v <;> rfl

theorem d_sweep (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) (4*k) ⟨3,Z4 k++L,R⟩ = some ⟨3,L,Z4 k++R⟩ := by
  simpa only [Z4,List.nil_append] using
    sweepL (table v) 3 [] [] [false,false,false,false] [false,false,false,false] 4
      (by intro a b; exact d_one v a b) k L R

theorem reset_tail (v : Variant) (R : List Bool) :
    run0 (table v) (resetTailCost v)
      ⟨3,[false,false,false,false,false,true,true],false::R⟩ =
      some (G 0 (false::R)) := by
  cases v <;> rfl

theorem reset_after_pre (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (4*k+resetTailCost v) (D k R) =
      some (G 0 (false::(Z4 k++[true,true,true,true]++R))) := by
  have h := d_sweep v k [false,false,false,false,false,true,true]
      ([false,true,true,true,true]++R)
  have h' : run0 (table v) (4*k) (D k R) =
      some ⟨3,[false,false,false,false,false,true,true],
        false::(Z4 k++[true,true,true,true]++R)⟩ := by
    simpa only [D,List.append_assoc,List.cons_append,List.nil_append,z4_comm] using h
  exact join0 h' (reset_tail v (Z4 k++[true,true,true,true]++R))

theorem reset_nil (v : Variant) (k : Nat) :
    run0 (table v) (resetPreCost v+4*k+resetTailCost v) (G (k+1) []) =
      some (G 0 (false::(Z4 k++[true,true,true,true]))) := by
  rw [show resetPreCost v+4*k+resetTailCost v =
    resetPreCost v+(4*k+resetTailCost v) by omega]
  simpa using join0 (reset_pre_nil v k) (reset_after_pre v k [])

theorem reset_cons (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (resetPreCost v+4*k+resetTailCost v) (G (k+1) (false::R)) =
      some (G 0 (false::(Z4 k++[true,true,true,true]++R))) := by
  rw [show resetPreCost v+4*k+resetTailCost v =
    resetPreCost v+(4*k+resetTailCost v) by omega]
  exact join0 (reset_pre_cons v k R) (reset_after_pre v k R)

theorem reset_suffix (v : Variant) (xs : List Bool) (k : Nat) :
    run0 (table v) (resetPreCost v+4*k+resetTailCost v) (G (k+1) (suffix xs)) =
      some (G 0 (false::(Z4 k++[true,true,true,true]++enc (rest xs)))) := by
  induction xs with
  | nil => simpa [suffix,rest,enc] using reset_nil v k
  | cons b xs ih =>
    cases b with
    | false => exact reset_cons v k (enc xs)
    | true => exact ih

def increment : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::increment xs

theorem increment_enc (xs : List Bool) :
    enc (increment xs) = Z4 (count xs)++[true,true,true,true]++enc (rest xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [increment,enc,count,rest,Z4,rep,List.cons_append,List.nil_append] at *
      rw [ih]

def stepCost (v : Variant) (xs : List Bool) : Nat :=
  scanCost v + (4*count xs+finishCost v) + (resetPreCost v+4*count xs+resetTailCost v)

theorem counter_step (v : Variant) (xs : List Bool) :
    run0 (table v) (stepCost v xs) (G 0 (false::enc xs)) =
      some (G 0 (false::enc (increment xs))) := by
  have h := join0 (scan_start v (enc xs)) (carry_all v xs 0)
  have h' : run0 (table v) (scanCost v+(4*count xs+finishCost v))
      (G 0 (false::enc xs)) = some (G (count xs+1) (suffix xs)) := by simpa using h
  rw [increment_enc]
  exact join0 h' (reset_suffix v xs (count xs))

def digits : Nat → List Bool
  | 0 => [true]
  | n+1 => increment (digits n)

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => G 0 (false::enc (digits n)))
    (enterCost v) (fun n => stepCost v (digits n)) (entry v)
    (by intro n; cases v <;> simp [stepCost,scanCost,finishCost,resetPreCost,resetTailCost] <;> omega)
    (by intro n; exact counter_step v (digits n)) m hm

#print axioms entry
#print axioms counter_step
#print axioms never
end BB6.Agent29D122FourCounter
