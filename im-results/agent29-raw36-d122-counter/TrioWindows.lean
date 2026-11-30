import Lean
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent29D122Trio
open Lean
inductive Variant where | i | ii | iii deriving DecidableEq, Repr
abbrev Ray := Nat → Bool
def push (b : Bool) (r : Ray) : Ray
  | 0 => b
  | n+1 => r n
def tail (r : Ray) : Ray := fun n => r (n+1)
def pre : List Bool → Ray → Ray
  | [], r => r
  | b::bs, r => push b (pre bs r)
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])
@[simp] theorem pre_nil (r : Ray) : pre [] r = r := rfl
@[simp] theorem pre_cons (b : Bool) (bs : List Bool) (r : Ray) : pre (b::bs) r = push b (pre bs r) := rfl
@[simp] theorem pre_append (a b : List Bool) (r : Ray) : pre (a++b) r = pre a (pre b r) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ih]
@[simp] theorem push_tail (r : Ray) : push (r 0) (tail r) = r := by
  funext n; cases n <;> rfl
structure Tape where
  q : Fin 6
  l : Ray
  r : Ray
structure Action where
  write : Bool
  right : Bool
  next : Fin 6
def f : Variant → Fin 6 | .iii => 4 | _ => 5
def table (v : Variant) (q : Fin 6) (b : Bool) : Option Action :=
  match q.val,b with
  | 0,false => some ⟨true,true,1⟩
  | 0,true => some ⟨false,false,f v⟩
  | 1,false => some ⟨true,true,2⟩
  | 1,true => some ⟨false,true,1⟩
  | 2,false => some ⟨false,true,3⟩
  | 2,true => some ⟨false,true,f v⟩
  | 3,false => some ⟨false,false,3⟩
  | 3,true => some ⟨true,true,4⟩
  | 4,false => some ⟨true,false,if v = .ii then 5 else 0⟩
  | 4,true => if v = .iii then some ⟨true,true,5⟩ else none
  | 5,false => some ⟨v != .iii,false,0⟩
  | 5,true => if v = .iii then none else some ⟨false,false,5⟩
  | _,_ => none
-- The head is included in the left ray.
def step (v : Variant) (z : Tape) : Option Tape := (table v z.q (z.l 0)).map fun a =>
  if a.right then ⟨a.next,push (z.r 0) (push a.write (tail z.l)),tail z.r⟩
  else ⟨a.next,tail z.l,push a.write z.r⟩
def run (v : Variant) : Nat → Tape → Option Tape
  | 0,z => some z
  | n+1,z => (step v z).bind (run v n)
theorem run_add (v : Variant) (n k : Nat) (z : Tape) : run v (n+k) z = (run v n z).bind (run v k) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [run]
    cases step v z with
    | none => rfl
    | some z => exact ih z
theorem join {v : Variant} {a b c : Tape} {n k : Nat} (h : run v n a = some b) (g : run v k b = some c) :
    run v (n+k) a = some c := by rw [run_add,h]; exact g
-- R selects the head just to the right of the cut, L just to its left.
def cutR (q : Fin 6) (l r : Ray) : Tape := ⟨q,push (r 0) l,tail r⟩
def cutL (q : Fin 6) (l r : Ray) : Tape := ⟨q,l,r⟩
def aCost (v : Variant) : Nat := if v = .iii then 10 else 8
def bCost (v : Variant) : Nat := if v = .iii then 18 else 14
def cCost (v : Variant) : Nat := if v = .iii then 18 else 16
def zCost (v : Variant) : Nat := if v = .iii then 6 else 4
def frameCost (v : Variant) : Nat := if v = .iii then 5 else 3
theorem base00 (v : Variant) (L R : Ray) :
    run v (6) (cutR 2 (pre (w "1") L) (pre (w "00") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "010") R)) := by cases v <;> rfl
theorem base010 (v : Variant) (L R : Ray) :
    run v (6) (cutR 2 (pre (w "1") L) (pre (w "010") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "0101") R)) := by cases v <;> rfl
theorem base110 (v : Variant) (L R : Ray) :
    run v (zCost v) (cutR 2 (pre (w "1") L) (pre (w "110") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "0100") R)) := by cases v <;> rfl
theorem enter0 (v : Variant) (L R : Ray) :
    run v (5) (cutR 2 (pre (w "1") L) (pre (w "100") R)) =
      some (cutR 2 (pre (w "1011") L) (pre (w "") R)) := by cases v <;> rfl
theorem enter1 (v : Variant) (L R : Ray) :
    run v (6) (cutR 2 (pre (w "1") L) (pre (w "1010") R)) =
      some (cutR 2 (pre (w "10011") L) (pre (w "") R)) := by cases v <;> rfl
theorem enter2 (v : Variant) (L R : Ray) :
    run v (7) (cutR 2 (pre (w "1") L) (pre (w "10110") R)) =
      some (cutR 2 (pre (w "100011") L) (pre (w "") R)) := by cases v <;> rfl
theorem exit0 (v : Variant) (L R : Ray) :
    run v (aCost v - 5) (cutL (f v) (pre (w "011") L) (pre (w "0") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "0010") R)) := by cases v <;> rfl
theorem reenter1 (v : Variant) (L R : Ray) :
    run v (4) (cutL (f v) (pre (w "0011") L) (pre (w "0") R)) =
      some (cutR 2 (pre (w "10111") L) (pre (w "") R)) := by cases v <;> rfl
theorem reenter2 (v : Variant) (L R : Ray) :
    run v (4) (cutL (f v) (pre (w "00011") L) (pre (w "0") R)) =
      some (cutR 2 (pre (w "101011") L) (pre (w "") R)) := by cases v <;> rfl
theorem exit1 (v : Variant) (L R : Ray) :
    run v (bCost v - 10) (cutL (f v) (pre (w "0111") L) (pre (w "0") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "00010") R)) := by cases v <;> rfl
theorem exit2 (v : Variant) (L R : Ray) :
    run v (cCost v - 11) (cutL (f v) (pre (w "01011") L) (pre (w "0") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "001010") R)) := by cases v <;> rfl
theorem rootEnter (v : Variant) (L R : Ray) :
    run v (3) (cutL 0 (pre (w "0") L) (pre (w "10") R)) =
      some (cutR 2 (pre (w "101") L) (pre (w "") R)) := by cases v <;> rfl
theorem frameEnter (v : Variant) (L R : Ray) :
    run v (5) (cutR 2 (pre (w "") L) (pre (w "100") R)) =
      some (cutR 2 (pre (w "101") L) (pre (w "") R)) := by cases v <;> rfl
theorem frameExit0 (v : Variant) (L R : Ray) :
    run v (2) (cutL (f v) (pre (w "01") L) (pre (w "0") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "010") R)) := by cases v <;> rfl
theorem frameExit (v : Variant) (L R : Ray) :
    run v (frameCost v) (cutL (f v) (pre (w "101") L) (pre (w "0") R)) =
      some (cutL (f v) (pre (w "") L) (pre (w "0100") R)) := by cases v <;> rfl
theorem rootExit (v : Variant) (L R : Ray) :
    run v (1) (cutL (f v) (pre (w "0") L) (pre (w "") R)) =
      some (cutL 0 (pre (w "") L) (pre (w "1") R)) := by cases v <;> rfl
end BB6.Agent29D122Trio
