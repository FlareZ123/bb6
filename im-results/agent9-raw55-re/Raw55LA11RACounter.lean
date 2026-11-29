import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LA11RA
open BB6Coverage BB6Coverage.Agent31Pump

def table (k : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨true,false,if k then 4 else 5⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def ones : Nat → List Bool
  | 0 => []
  | n+1 => true :: ones n

theorem ones_add (a b : Nat) : ones (a+b) = ones a ++ ones b := by
  induction a with
  | zero => simp [ones]
  | succ a ih => rw [Nat.succ_add]; simp [ones,ih]

/-- The counter uses nonzero two-bit digits, with an optional terminal one. -/
inductive Digit where | lo | mid | hi

def enc : List Digit → Bool → List Bool
  | [], t => if t then [true] else []
  | .lo::xs,t => false::true::enc xs t
  | .mid::xs,t => true::false::enc xs t
  | .hi::xs,t => true::true::enc xs t

def next : List Digit → Bool → List Digit × Bool
  | [],true => ([.lo],false)
  | [],false => ([.hi,.mid],true)
  | .lo::xs,t => let p := next xs t; (.hi::p.1,p.2)
  | .mid::xs,t => (.lo::xs,t)
  | .hi::xs,t => (.mid::xs,t)

def boundary (w : List Bool) : Z0 := ⟨4,[true,false,false],w⟩
def active (j : Nat) (w : List Bool) : Z0 :=
  ⟨0,w.headD false :: (ones (j+2) ++ [false]),w.tail⟩

theorem setup (k : Bool) (w : List Bool) :
    run0 (table k) 3 (boundary w) = some (active 0 w) := by rfl

theorem scanLo (k : Bool) (j : Nat) (R : List Bool) :
    run0 (table k) 2 (active j (false::true::R)) = some (active (j+2) R) := by rfl

theorem back (k : Bool) (n j : Nat) (R : List Bool) :
    run0 (table k) n ⟨2,ones n ++ [false],ones j ++ R⟩ =
      some ⟨2,[false],ones (j+n) ++ R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem reset (k : Bool) (n : Nat) (R : List Bool) :
    run0 (table k) (n+4) ⟨2,ones (n+2) ++ [false],R⟩ =
      some (boundary (ones n ++ R)) := by
  have h := back k (n+2) 0 R
  rw [Nat.zero_add] at h
  have h1 : run0 (table k) 2 ⟨2,[false],ones (n+2) ++ R⟩ =
      some (boundary (ones n ++ R)) := by rfl
  have H := join0 h h1
  exact H

def costMid (k : Bool) : Nat := if k then 5 else 3
def costEmpty (k : Bool) : Nat := if k then 14 else 12

theorem turnHi (k : Bool) (j : Nat) (R : List Bool) :
    run0 (table k) 2 (active j (true::true::R)) =
      some ⟨2,ones (j+3) ++ [false],false::R⟩ := by rfl

theorem turnMid (k : Bool) (j : Nat) (R : List Bool) :
    run0 (table k) (costMid k) (active j (true::false::R)) =
      some ⟨2,ones (j+2) ++ [false],false::true::R⟩ := by cases k <;> rfl

theorem turnTail (k : Bool) (j : Nat) :
    run0 (table k) (costMid k) (active j [true]) =
      some ⟨2,ones (j+2) ++ [false],[false,true]⟩ := by cases k <;> rfl

theorem turnEmpty (k : Bool) (j : Nat) :
    run0 (table k) (costEmpty k) (active j []) =
      some ⟨2,ones (j+5) ++ [false],[false,true]⟩ := by cases k <;> rfl

def scanCost (k : Bool) : List Digit → Bool → Nat → Nat
  | [],false,j => costEmpty k+(j+3+4)
  | [],true,j => costMid k+(j+4)
  | .lo::xs,t,j => 2+scanCost k xs t (j+2)
  | .mid::_,_,j => costMid k+(j+4)
  | .hi::_,_,j => 2+(j+1+4)

theorem scanAdvance (k : Bool) (xs : List Digit) (t : Bool) (j : Nat) :
    run0 (table k) (scanCost k xs t j) (active j (enc xs t)) =
      some (boundary (ones j ++ enc (next xs t).1 (next xs t).2)) := by
  induction xs generalizing j with
  | nil =>
    cases t with
    | false =>
      have h := join0 (turnEmpty k j) (reset k (j+3) [false,true])
      rw [ones_add j 3] at h
      simpa [scanCost,enc,next,ones,List.append_assoc] using h
    | true =>
      have h := join0 (turnTail k j) (reset k j [false,true])
      exact h
  | cons d xs ih =>
    cases d with
    | lo =>
      have H := join0 (scanLo k j (enc xs t)) (ih (j+2))
      rw [ones_add j 2] at H
      simpa [scanCost,enc,next,ones,List.append_assoc] using H
    | mid =>
      have h := join0 (turnMid k j (enc xs t)) (reset k j (false::true::enc xs t))
      exact h
    | hi =>
      have h := join0 (turnHi k j (enc xs t)) (reset k (j+1) (false::enc xs t))
      rw [ones_add j 1] at h
      simpa [scanCost,enc,next,ones,List.append_assoc] using h

def cost (k : Bool) (xs : List Digit) (t : Bool) := 3+scanCost k xs t 0

theorem advance (k : Bool) (xs : List Digit) (t : Bool) :
    run0 (table k) (cost k xs t) (boundary (enc xs t)) =
      some (boundary (enc (next xs t).1 (next xs t).2)) := by
  have h := join0 (setup k (enc xs t)) (scanAdvance k xs t 0)
  exact h

def words : Nat → List Digit × Bool
  | 0 => ([.mid],true)
  | n+1 => next (words n).1 (words n).2

def entry (k : Bool) : Nat := if k then 19 else 17

theorem first (k : Bool) :
    run0 (table k) (entry k) ⟨0,[],[]⟩ = some (boundary (enc (words 0).1 (words 0).2)) := by cases k <;> rfl

theorem never (k : Bool) (m : Machine) (hm : compatible (table k) m) : NeverHalts m := by
  apply never_of_growth (table k) (fun n => boundary (enc (words n).1 (words n).2))
    (entry k) (fun n => cost k (words n).1 (words n).2) (first k)
  · intro n
    unfold cost
    omega
  · intro n
    exact advance k (words n).1 (words n).2
  · exact hm

namespace M613
abbrev table := BB6.Agent9Raw55LA11RA.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent9Raw55LA11RA.never true m hm
end M613
namespace M621
abbrev table := BB6.Agent9Raw55LA11RA.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent9Raw55LA11RA.never false m hm
end M621

#print axioms advance
#print axioms never
#print axioms M613.never
#print axioms M621.never
end BB6.Agent9Raw55LA11RA
