import Std

namespace Counter6

inductive V where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15
  deriving DecidableEq, Repr

open V

def aD : V → Bool
  | v4 | v5 | v6 | v7 | v8 | v9 | v14 | v15 => true
  | _ => false

def bF : V → Bool
  | v0 | v1 | v7 | v13 | v14 | v15 => false
  | _ => true

def cR : V → Bool
  | v1 | v4 | v8 | v11 | v12 | v14 => true
  | _ => false

def eB : V → Bool
  | v0 | v3 | v6 | v7 => true
  | _ => false

def fR : V → Bool
  | v4 | v5 | v10 | v11 => true
  | _ => false

inductive Q where | A | B | C | D | E | F
  deriving DecidableEq, Repr
open Q

-- (write, move right, next state)
def table (v : V) (q : Q) (b : Bool) : Option (Bool × Bool × Q) :=
  match q, b with
  | A, false => some (true,true,B)
  | A, true => if aD v then some (false,true,D) else some (true,true,A)
  | B, false => some (false,true,C)
  | B, true => some (true,true,if bF v then F else C)
  | C, false => some (true,cR v,D)
  | C, true => if bF v then none else some (false,false,F)
  | D, false => some (false,false,E)
  | D, true => some (true,false,E)
  | E, false => some (true,true,A)
  | E, true => if eB v then some (false,false,B) else some (true,false,D)
  | F, false => if bF v then some (true,fR v,D) else none
  | F, true => some (false,false,if bF v then F else C)

abbrev Side := Nat → Bool
def blank : Side := fun _ => false
def push (b : Bool) (s : Side) : Side := fun n => match n with | 0 => b | n+1 => s n
def pop (s : Side) : Side := fun n => s (n+1)
def pre : List Bool → Side → Side
  | [], s => s
  | b::bs, s => push b (pre bs s)

def rep (b : Bool) : Nat → Side → Side
  | 0, s => s
  | n+1, s => push b (rep b n s)

theorem rep_add (b : Bool) (n m : Nat) (s : Side) :
    rep b (n+m) s = rep b n (rep b m s) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add, rep, rep, ih]

theorem push_pop (s : Side) : push (s 0) (pop s) = s := by
  funext n; cases n <;> rfl

@[simp] theorem pop_push (b : Bool) (s : Side) : pop (push b s) = s := rfl
@[simp] theorem head_push (b : Bool) (s : Side) : push b s 0 = b := rfl
@[simp] theorem pop_blank : pop blank = blank := rfl
@[simp] theorem head_blank : blank 0 = false := rfl
@[simp] theorem push_false_blank : push false blank = blank := by
  funext n; cases n <;> rfl

structure Cfg where
  q : Q
  l : Side
  r : Side

def step (v : V) (s : Cfg) : Option Cfg :=
  match table v s.q (s.r 0) with
  | none => none
  | some (b, true, q) => some ⟨q, push b s.l, pop s.r⟩
  | some (b, false, q) => some ⟨q, pop s.l, push (s.l 0) (push b (pop s.r))⟩

def run (v : V) : Nat → Cfg → Option Cfg
  | 0, s => some s
  | n+1, s => (step v s).bind (run v n)

theorem run_add (v : V) (n m : Nat) (s : Cfg) :
    run v (n+m) s = (run v n s).bind (run v m) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases h : step v s with
    | none => rfl
    | some t => exact ih t

theorem run_trans {v : V} {n m : Nat} {s t u : Cfg}
    (h : run v n s = some t) (g : run v m t = some u) :
    run v (n+m) s = some u := by rw [run_add,h]; exact g

def dCost (v : V) : Nat := if eB v then 4 else 2
def aCost (v : V) : Nat := if aD v then 3 else 1
def qErase (v : V) : Q := if bF v then F else C
def t010 (v : V) : Nat := if (if bF v then fR v else cR v) then 5 else 3
def t000 (v : V) : Nat := if eB v || cR v then 7 else 5
def tEndErase (v : V) : Nat := if (if bF v then fR v else cR v) then 14 else 10
def tEntry7 (v : V) : Nat := if cR v then 5 else 3
def tEnd7 (v : V) : Nat := tEndErase v + dCost v + 4
def tHalt (v : V) : Nat := if bF v then 2 else 3

-- Two-cell D-left translation, valid for arbitrary external tapes.
theorem d_pair (v : V) (l r : Side) :
    run v (dCost v) ⟨D, pre [true,true] l,r⟩ =
      some ⟨D,l,pre [true,true] r⟩ := by
  rw [← push_pop r]
  cases h : r 0 <;> cases v <;> rfl

-- A right translation across one 1.
theorem a_one (v : V) (l r : Side) :
    run v (aCost v) ⟨A,l,push true r⟩ = some ⟨A,push true l,r⟩ := by
  rw [← push_pop r]
  cases h : r 0 <;> cases v <;> rfl

theorem erase_pair (v : V) (l r : Side) :
    run v 2 ⟨qErase v,pre [true,true] l,push true r⟩ =
      some ⟨qErase v,l,pre [true,false,false] r⟩ := by
  cases v <;> rfl

theorem turn010 (v : V) (l r : Side) :
    run v (t010 v) ⟨A,pre [true,true,true] l,pre [false,true,false] r⟩ =
      some ⟨D,pre [true,true,true,true] l,pre [true,true] r⟩ := by
  rw [← push_pop r]
  cases h : r 0 <;> cases v <;> rfl

theorem turn000 (v : V) (l r : Side) :
    run v (t000 v) ⟨A,pre [true,true,true] l,pre [false,false,false] r⟩ =
      some ⟨D,pre [true,true] l,pre [true,true,false,true] r⟩ := by
  rw [← push_pop r]
  cases h : r 0 <;> cases v <;> rfl

theorem turn011 (v : V) (l r : Side) :
    run v 2 ⟨A,l,pre [false,true,true] r⟩ =
      some ⟨qErase v,pre [true,true] l,push true r⟩ := by
  cases v <;> rfl

theorem endErase (v : V) (r : Side) :
    run v (tEndErase v) ⟨qErase v,pre [true,true,true] blank,pre [true,false,false] r⟩ =
      some ⟨D,pre [true,true] blank,pre [true,true,false,false,false,false,false] r⟩ := by
  cases v <;> rfl

theorem entry7 (v : V) (l : Side) :
    run v (tEntry7 v) ⟨A,pre [true,true,true] l,blank⟩ =
      some ⟨D,pre [true,true,true,true] l,pre [false,true] blank⟩ := by
  cases v <;> simp [tEntry7,cR,run,step,table,pre,Option.bind,aD,bF,eB,fR]

theorem end7 (v : V) (r : Side) :
    run v (tEnd7 v) ⟨D,push true blank,pre [true,true,true] r⟩ =
      some ⟨D,pre [true,true] blank,pre [true,true,false,false,false,true,true] r⟩ := by
  cases v <;> rfl

theorem haltBoundary (v : V) (l : Side) :
    run v (tHalt v + 1) ⟨A,l,pre [false,false,true] blank⟩ = none := by
  cases v <;> rfl

theorem haltBoundary_live (v : V) (l : Side) :
    ∃ t, run v (tHalt v) ⟨A,l,pre [false,false,true] blank⟩ = some t := by
  cases v <;> exact ⟨_, rfl⟩

-- Exact sweep clocks, with unrestricted untouched tails.
theorem d_many (v : V) (n : Nat) (l r : Side) :
    run v (n * dCost v) ⟨D,rep true (2*n) l,r⟩ =
      some ⟨D,l,rep true (2*n) r⟩ := by
  induction n generalizing r with
  | zero => simp [rep, run]
  | succ n ih =>
    rw [show 2*(n+1) = 2+2*n by omega]
    have h := d_pair v (rep true (2*n) l) r
    have g := ih (rep true 2 r)
    have h' := run_trans h g
    change run v (dCost v+n*dCost v) ⟨D,rep true 2 (rep true (2*n) l),r⟩ =
      some ⟨D,l,rep true (2*n) (rep true 2 r)⟩ at h'
    simp only [← rep_add] at h'
    rw [show 2*n+2 = 2+2*n by omega] at h'
    simpa only [Nat.succ_mul,Nat.add_comm (n*dCost v) (dCost v)] using h'

theorem a_many (v : V) (n : Nat) (l r : Side) :
    run v (n * aCost v) ⟨A,l,rep true n r⟩ = some ⟨A,rep true n l,r⟩ := by
  induction n generalizing l with
  | zero => simp [rep, run]
  | succ n ih =>
    have h := a_one v l (rep true n r)
    have g := ih (push true l)
    have h' := run_trans h g
    change run v (aCost v + n*aCost v) ⟨A,l,rep true (n+1) r⟩ =
      some ⟨A,rep true n (rep true 1 l),r⟩ at h'
    rw [← rep_add] at h'
    simpa only [Nat.succ_mul,Nat.add_comm (n*aCost v) (aCost v)] using h'

theorem erase_many (v : V) (n : Nat) (l r : Side) :
    run v (2*n) ⟨qErase v,rep true (2*n) l,push true r⟩ =
      some ⟨qErase v,l,push true (rep false (2*n) r)⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2+2*n by omega]
    have h := erase_pair v (rep true (2*n) l) r
    have g := ih (rep false 2 r)
    have h' := run_trans h g
    change run v (2+2*n) ⟨qErase v,rep true 2 (rep true (2*n) l),push true r⟩ =
      some ⟨qErase v,l,push true (rep false (2*n) (rep false 2 r))⟩ at h'
    simp only [← rep_add] at h'
    rw [show 2*n+2 = 2+2*n by omega] at h'
    exact h'

def Dbase (a b : Nat) (r : Side) : Cfg :=
  ⟨D,rep true (2*a+2) blank,rep true (2*b+2) r⟩

theorem shiftHub (v : V) (a b : Nat) (r : Side) :
    run v (a*dCost v) (Dbase a b r) = some (Dbase 0 (a+b) r) := by
  unfold Dbase
  have h := d_many v a (rep true 2 blank) (rep true (2*b+2) r)
  simp only [← rep_add] at h
  rw [show 2*a+(2*b+2)=2*(a+b)+2 by omega] at h
  exact h

theorem leftBounce (v : V) (r : Side) :
    run v 2 ⟨D,blank,push true r⟩ = some ⟨A,push true blank,push true r⟩ := by
  cases v <;> rfl

def aClock (v : V) (b : Nat) : Nat := dCost v + 2 + (2*b+4)*aCost v

theorem toA (v : V) (b : Nat) (r : Side) :
    run v (aClock v b) (Dbase 0 b r) = some ⟨A,rep true (2*b+5) blank,r⟩ := by
  have h := d_pair v blank (rep true (2*b+2) r)
  change run v (dCost v) (Dbase 0 b r) =
    some ⟨D,blank,rep true 2 (rep true (2*b+2) r)⟩ at h
  rw [← rep_add] at h
  rw [show 2+(2*b+2)=1+(2*b+3) by omega, rep_add true 1 (2*b+3) r] at h
  have g := leftBounce v (rep true (2*b+3) r)
  have h' := run_trans h g
  change run v (dCost v+2) (Dbase 0 b r) =
    some ⟨A,push true blank,rep true 1 (rep true (2*b+3) r)⟩ at h'
  rw [← rep_add] at h'
  rw [show 1+(2*b+3)=2*b+4 by omega] at h'
  have h'' := run_trans h' (a_many v (2*b+4) (rep true 1 blank) r)
  rw [← rep_add,show 2*b+4+1=2*b+5 by omega] at h''
  exact h''

def clock010 (v : V) (b : Nat) := aClock v b + t010 v
def clock000 (v : V) (b : Nat) := aClock v b + t000 v
def clock011 (v : V) (b : Nat) := aClock v b + 2 + 2*(b+2) + tEndErase v
def clock7 (v : V) (b : Nat) := aClock v b + aCost v + tEntry7 v + (b+3)*dCost v + tEnd7 v
def clockHalt (v : V) (b : Nat) := aClock v b + tHalt v

theorem hub010 (v : V) (b : Nat) (r : Side) :
    run v (clock010 v b) (Dbase 0 b (pre [false,true,false] r)) =
      some (Dbase (b+2) 0 r) := by
  have h := toA v b (pre [false,true,false] r)
  rw [show 2*b+5=3+(2*b+2) by omega,rep_add true 3 (2*b+2) blank] at h
  have h' := run_trans h (turn010 v (rep true (2*b+2) blank) r)
  change run v (clock010 v b) (Dbase 0 b (pre [false,true,false] r)) =
    some ⟨D,rep true 4 (rep true (2*b+2) blank),rep true 2 r⟩ at h'
  rw [← rep_add] at h'
  rw [show 4+(2*b+2)=2*(b+2)+2 by omega] at h'
  exact h'

theorem hub000 (v : V) (b : Nat) (r : Side) :
    run v (clock000 v b) (Dbase 0 b (pre [false,false,false] r)) =
      some (Dbase (b+1) 0 (pre [false,true] r)) := by
  have h := toA v b (pre [false,false,false] r)
  rw [show 2*b+5=3+(2*b+2) by omega,rep_add true 3 (2*b+2) blank] at h
  have h' := run_trans h (turn000 v (rep true (2*b+2) blank) r)
  change run v (clock000 v b) (Dbase 0 b (pre [false,false,false] r)) =
    some ⟨D,rep true 2 (rep true (2*b+2) blank),pre [true,true,false,true] r⟩ at h'
  rw [← rep_add] at h'
  rw [show 2+(2*b+2)=2*(b+1)+2 by omega] at h'
  exact h'

theorem hub011 (v : V) (b : Nat) (r : Side) :
    run v (clock011 v b) (Dbase 0 b (pre [false,true,true] r)) =
      some (Dbase 0 0 (pre [false,false,false] (rep false (2*(b+2)) r))) := by
  have h := run_trans (toA v b (pre [false,true,true] r))
    (turn011 v (rep true (2*b+5) blank) r)
  change run v (aClock v b+2) (Dbase 0 b (pre [false,true,true] r)) =
    some ⟨qErase v,rep true 2 (rep true (2*b+5) blank),push true r⟩ at h
  rw [← rep_add] at h
  rw [show 2+(2*b+5)=2*(b+2)+3 by omega,rep_add] at h
  have g := erase_many v (b+2) (rep true 3 blank) r
  have h' := run_trans h g
  rw [show 2*(b+2)=2+(2*b+2) by omega,rep_add false 2 (2*b+2) r] at h'
  have h'' := run_trans h' (endErase v (rep false (2*b+2) r))
  rw [← show 2*(b+2)=2+(2*b+2) by omega] at h''
  change run v (clock011 v b) (Dbase 0 b (pre [false,true,true] r)) =
    some (Dbase 0 0 (rep false 5 (rep false (2*b+2) r))) at h''
  rw [← rep_add] at h''
  rw [show 5+(2*b+2)=3+2*(b+2) by omega,rep_add false 3 (2*(b+2)) r] at h''
  exact h''

theorem hub7 (v : V) (b : Nat) :
    run v (clock7 v b) (Dbase 0 b (push true blank)) =
      some (Dbase 0 0 (pre [false,false,false] (rep true (2*b+5) (pre [false,true] blank)))) := by
  have h := run_trans (toA v b (push true blank))
    (a_one v (rep true (2*b+5) blank) blank)
  change run v (aClock v b+aCost v) (Dbase 0 b (push true blank)) =
    some ⟨A,rep true 1 (rep true (2*b+5) blank),blank⟩ at h
  rw [← rep_add] at h
  rw [show 1+(2*b+5)=3+(2*b+3) by omega,rep_add true 3 (2*b+3) blank] at h
  have h' := run_trans h (entry7 v (rep true (2*b+3) blank))
  change run v (aClock v b+aCost v+tEntry7 v) (Dbase 0 b (push true blank)) =
    some ⟨D,rep true 4 (rep true (2*b+3) blank),pre [false,true] blank⟩ at h'
  rw [← rep_add] at h'
  rw [show 4+(2*b+3)=2*(b+3)+1 by omega,rep_add] at h'
  have h'' := run_trans h' (d_many v (b+3) (rep true 1 blank) (pre [false,true] blank))
  rw [show 2*(b+3)=3+(2*b+3) by omega, rep_add true 3 (2*b+3) (pre [false,true] blank)] at h''
  have h3 := run_trans h'' (end7 v (rep true (2*b+3) (pre [false,true] blank)))
  change run v (clock7 v b) (Dbase 0 b (push true blank)) =
    some (Dbase 0 0 (pre [false,false,false] (rep true 2 (rep true (2*b+3) (pre [false,true] blank))))) at h3
  rw [← rep_add] at h3
  rw [show 2+(2*b+3)=2*b+5 by omega] at h3
  exact h3

theorem hubHalt (v : V) (b : Nat) :
    run v (clockHalt v b+1) (Dbase 0 b (pre [false,false,true] blank)) = none := by
  rw [clockHalt, Nat.add_assoc, run_add, toA]
  exact haltBoundary v _

theorem hubHalt_live (v : V) (b : Nat) :
    ∃ t, run v (clockHalt v b) (Dbase 0 b (pre [false,false,true] blank)) = some t := by
  rw [clockHalt,run_add,toA]
  exact haltBoundary_live v _


end Counter6
