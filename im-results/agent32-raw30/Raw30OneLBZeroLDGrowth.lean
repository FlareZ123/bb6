import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLBZeroLDGrowth
open BB6Coverage BB6Coverage.Agent31Pump

-- v=false: 1RB1RF1RC0LD0RD1LB1LB1LE0RA0LE1RA---
-- v=true:  1RB1RF1RC0LD0RD1LB1LB1LE0RF0LE1RA---
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,if v then 5 else 0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none
inductive Digit where
  | d0 | d1 | d2 | d3 | d4
  deriving DecidableEq, Repr

def bits : Digit → List Bool
  | .d0 => [false,false,false,false]
  | .d1 => [false,true,false,true]
  | .d2 => [true,false,false,true]
  | .d3 => [false,false,true,false]
  | .d4 => [true,false,true,false]

def word : List Digit → List Bool
  | [] => []
  | d::ds => bits d ++ word ds

def inc : List Digit → List Digit
  | [] => [.d1]
  | .d0::ds => .d1::ds
  | .d1::ds => .d2::ds
  | .d2::ds => .d3::ds
  | .d3::ds => .d4::ds
  | .d4::ds => .d0::inc ds

def cost : List Digit → Nat
  | [] => 9
  | .d0::_ => 9
  | .d1::_ => 3
  | .d2::_ => 7
  | .d3::_ => 5
  | .d4::ds => 4+cost ds+4

def startAt (L : List Bool) (ds : List Digit) : Z0 :=
  ⟨0,(word ds).headD false::L,(word ds).tail⟩

theorem carry (v : Bool) (L : List Bool) (ds : List Digit) :
    run0 (table v) 4 (startAt L (.d4::ds)) =
      some (startAt ([true,true,true,true]++L) ds) := by rfl

theorem clear (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨4,[true,true,true,true]++L,R⟩ =
      some ⟨4,L,[false,false,false,false]++R⟩ := by rfl

theorem increment (v : Bool) (ds : List Digit) (L : List Bool) :
    run0 (table v) (cost ds) (startAt L ds) = some ⟨4,L,word (inc ds)⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | d0 => rfl
    | d1 => rfl
    | d2 => rfl
    | d3 => rfl
    | d4 =>
      exact join0 (join0 (carry v L ds) (ih ([true,true,true,true]++L)))
        (clear v L (word (inc ds)))

def frame (v : Bool) : List Bool := if v then [true,false] else [false]
def entryTime (v : Bool) : Nat := if v then 31 else 10
def firstDigits (v : Bool) : List Digit := if v then [.d0,.d1] else [.d1]
def exitCost (v : Bool) : Nat := if v then 3 else 1

theorem finish (v : Bool) (ds : List Digit) :
    run0 (table v) (exitCost v) ⟨4,frame v,word ds⟩ =
      some (startAt (frame v) ds) := by cases v <;> rfl

def orbit (v : Bool) : Nat → List Digit
  | 0 => firstDigits v
  | n+1 => inc (orbit v n)
def family (v : Bool) (n : Nat) : Z0 := startAt (frame v) (orbit v n)

theorem entry (v : Bool) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (family v 0) := by
  cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (cost (orbit v n)+exitCost v) (family v n) = some (family v (n+1)) :=
  join0 (increment v (orbit v n) (frame v)) (finish v (inc (orbit v n)))

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (family v) (entryTime v)
    (fun n => cost (orbit v n)+exitCost v) (entry v)
    (by intro n; cases v <;> simp [exitCost]) (growth v) m hm

namespace RA
def table := _root_.BB6.Agent32Raw30OneLBZeroLDGrowth.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  _root_.BB6.Agent32Raw30OneLBZeroLDGrowth.never false m hm
#print axioms never
end RA

namespace RF
def table := _root_.BB6.Agent32Raw30OneLBZeroLDGrowth.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  _root_.BB6.Agent32Raw30OneLBZeroLDGrowth.never true m hm
#print axioms never
end RF

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneLBZeroLDGrowth
