import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RA
open BB6Coverage BB6Coverage.Agent31Pump

def increment : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::increment xs

def digits : Nat → List Bool
  | 0 => [true]
  | n+1 => increment (digits n)

def code (one : List Bool) : List Bool → List Bool
  | [] => []
  | b::xs => (if b then one else [false,false,false]) ++ code one xs

def carryCost (base : Nat) : List Bool → Nat
  | [] => base
  | false::_ => base
  | true::xs => 3 + carryCost base xs + 3

theorem carryCost_pos (base : Nat) (xs : List Bool) (h : 0 < base) : 0 < carryCost base xs := by
  cases xs with
  | nil => exact h
  | cons b xs => cases b <;> simp [carryCost] <;> omega

namespace M276
-- Literal 1RB0LF_1RC---_0RD1RA_1LD0RE_1LC0RA_1LE0LF.
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev enc := code [false,true,false]

theorem push (L R : List Bool) : run0 table 3
    ⟨0,false::L,[false,true,false]++R⟩ =
    some ⟨0,false::true::true::true::L,R⟩ := by rfl

theorem empty (L : List Bool) : run0 table 13 ⟨0,false::L,[]⟩ =
    some ⟨5,L,[false,false,true,false]⟩ := by rfl

theorem stop (L R : List Bool) : run0 table 13
    ⟨0,false::L,[false,false,false]++R⟩ =
    some ⟨5,L,[false,false,true,false]++R⟩ := by rfl

theorem pop (L R : List Bool) : run0 table 3 ⟨5,true::true::true::L,R⟩ =
    some ⟨5,L,false::false::false::R⟩ := by rfl

theorem carry (L : List Bool) (xs : List Bool) :
    run0 table (carryCost 13 xs) ⟨0,false::L,enc xs⟩ =
      some ⟨5,L,false::enc (increment xs)⟩ := by
  induction xs generalizing L with
  | nil => exact empty L
  | cons b xs ih =>
    cases b with
    | false => exact stop L (enc xs)
    | true => exact join0 (join0 (push L (enc xs)) (ih (true::true::true::L))) (pop L (false::enc (increment xs)))

theorem finish (R : List Bool) : run0 table 5
    ⟨5,[false,false,false],false::R⟩ = some ⟨0,[false,false,false,false],R⟩ := by rfl

def family (n : Nat) : Z0 := ⟨0,[false,false,false,false],enc (digits n)⟩
def cost (n : Nat) : Nat := carryCost 13 (digits n)+5

theorem entry : run0 table 18 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) :=
  join0 (carry [false,false,false] (digits n)) (finish (enc (increment (digits n))))

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 18 cost entry positive growth m hm
#print axioms growth
#print axioms never
end M276

namespace M1563
-- Literal 1RB1LE_1RC1RB_0RD---_1LD0RE_1LF0RA_0RA0LF.
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev enc := code [true,true,true]

def scan (L R : List Bool) : Z0 := ⟨1,R.headD false :: true :: L,R.tail⟩

theorem push (L R : List Bool) : run0 table 3 (scan L ([true,true,true]++R)) =
    some (scan (true::true::true::L) R) := by rfl

theorem empty (L : List Bool) : run0 table 12 (scan L []) =
    some ⟨5,L,[false,true,true,true]⟩ := by rfl

theorem stop (L R : List Bool) : run0 table 12 (scan L ([false,false,false]++R)) =
    some ⟨5,L,[false,true,true,true]++R⟩ := by rfl

theorem pop (L R : List Bool) : run0 table 3 ⟨5,true::true::true::L,R⟩ =
    some ⟨5,L,false::false::false::R⟩ := by rfl

theorem carry (L : List Bool) (xs : List Bool) :
    run0 table (carryCost 12 xs) (scan L (enc xs)) =
      some ⟨5,L,false::enc (increment xs)⟩ := by
  induction xs generalizing L with
  | nil => exact empty L
  | cons b xs ih =>
    cases b with
    | false => exact stop L (enc xs)
    | true => exact join0 (join0 (push L (enc xs)) (ih (true::true::true::L))) (pop L (false::enc (increment xs)))

theorem start (R : List Bool) : run0 table 1 ⟨0,[false,false],R⟩ =
    some (scan [false] R) := by rfl

theorem finish (R : List Bool) : run0 table 1
    ⟨5,[false],false::R⟩ = some ⟨0,[false,false],R⟩ := by rfl

def family (n : Nat) : Z0 := ⟨0,[false,false],enc (digits n)⟩
def cost (n : Nat) : Nat := 1+carryCost 12 (digits n)+1

theorem entry : run0 table 14 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) :=
  join0 (join0 (start (enc (digits n))) (carry [false] (digits n))) (finish (enc (increment (digits n))))

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 14 cost entry positive growth m hm
#print axioms growth
#print axioms never
end M1563
end BB6Coverage.Agent25Raw55RA
