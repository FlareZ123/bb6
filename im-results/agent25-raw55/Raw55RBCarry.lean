import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RB.Carry
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | m471 | m760 | m1292

def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .m760 => some (some ⟨false,true,3⟩)
    | _ => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with
    | .m471 => ⟨false,true,4⟩
    | .m760 => ⟨true,false,0⟩
    | .m1292 => ⟨true,false,2⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def overhead : Variant → Nat
  | .m471 => 0
  | .m760 => 4
  | .m1292 => 2

def startTime : Variant → Nat
  | .m471 => 13
  | .m760 => 17
  | .m1292 => 15

abbrev zeros : List Bool := [false,false,false,false]
abbrev one : List Bool := [false,false,true,false]
abbrev terminal : List Bool := [false,false,true]

def enc : List Bool → List Bool
  | [] => terminal
  | b::xs => (if b then one else zeros) ++ enc xs

def increment : List Bool → List Bool
  | [] => [false]
  | false::xs => true::xs
  | true::xs => false::increment xs

def digits : Nat → List Bool
  | 0 => []
  | n+1 => increment (digits n)

theorem push (v : Variant) (L R : List Bool) : run0 (table v) (8+overhead v)
    ⟨1,false::L,one++R⟩ = some ⟨1,false::(zeros++L),R⟩ := by cases v <;> rfl

theorem stop (v : Variant) (L R : List Bool) : run0 (table v) (11+overhead v)
    ⟨1,false::L,zeros++R⟩ = some ⟨5,L,false::(one++R)⟩ := by cases v <;> rfl

theorem pushEnd (v : Variant) (L : List Bool) : run0 (table v) (8+overhead v)
    ⟨1,false::L,terminal⟩ = some ⟨1,false::(zeros++L),[]⟩ := by cases v <;> rfl

theorem stopBlank (v : Variant) (L : List Bool) : run0 (table v) (11+overhead v)
    ⟨1,false::L,[]⟩ = some ⟨5,L,false::terminal⟩ := by cases v <;> rfl

theorem pop (v : Variant) (L R : List Bool) : run0 (table v) 4
    ⟨5,zeros++L,R⟩ = some ⟨5,L,zeros++R⟩ := by cases v <;> rfl

def carryCost (v : Variant) : List Bool → Nat
  | [] => (8+overhead v)+(11+overhead v)+4
  | false::_ => 11+overhead v
  | true::xs => (8+overhead v)+carryCost v xs+4

theorem carry (v : Variant) (L : List Bool) (xs : List Bool) :
    run0 (table v) (carryCost v xs) ⟨1,false::L,enc xs⟩ =
      some ⟨5,L,false::enc (increment xs)⟩ := by
  induction xs generalizing L with
  | nil => exact join0 (join0 (pushEnd v L) (stopBlank v (zeros++L))) (pop v L (false::terminal))
  | cons b xs ih =>
    cases b with
    | false => exact stop v L (enc xs)
    | true => exact join0 (join0 (push v L (enc xs)) (ih (zeros++L))) (pop v L (false::enc (increment xs)))

def family (n : Nat) : Z0 := ⟨1,[false,true],enc (digits n)⟩
def cost (v : Variant) (n : Nat) : Nat := carryCost v (digits n)+1

theorem finish (v : Variant) (R : List Bool) : run0 (table v) 1
    ⟨5,[true],false::R⟩ = some ⟨1,[false,true],R⟩ := by cases v <;> rfl

theorem entry (v : Variant) : run0 (table v) (startTime v) ⟨0,[],[]⟩ = some (family 0) := by cases v <;> rfl
theorem growth (v : Variant) (n : Nat) : run0 (table v) (cost v n) (family n) = some (family (n+1)) :=
  join0 (carry v [true] (digits n)) (finish v (enc (increment (digits n))))

theorem positive (v : Variant) (n : Nat) : 0 < cost v n := by unfold cost; omega

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family (startTime v) (cost v) (entry v) (positive v) (growth v) m hm

#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RB.Carry
