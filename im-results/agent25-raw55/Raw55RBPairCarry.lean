import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RB.PairCarry
open BB6Coverage BB6Coverage.Agent31Pump
inductive Variant where
  | m175 | m176 | m752

def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .m752 => some (some ⟨false,true,2⟩)
    | _ => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with
    | .m752 => ⟨true,false,0⟩
    | _ => ⟨false,false,5⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some (match v with
    | .m175 => ⟨true,false,2⟩
    | .m176 => ⟨true,false,3⟩
    | .m752 => ⟨false,false,5⟩))
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => match v with
    | .m752 => none
    | _ => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some (match v with
    | .m752 => ⟨true,true,3⟩
    | _ => ⟨false,false,4⟩))
  | _,_ => none

def scanTime : Variant → Nat
  | .m176 => 4
  | _ => 6

def returnTime : Variant → Nat
  | .m752 => 8
  | _ => 4

def beginTime : Variant → Nat
  | .m752 => 3
  | _ => 9

def finishTime : Variant → Nat
  | .m752 => 1
  | _ => 3

def stopTime : Variant → Nat
  | .m752 => 10
  | _ => 14

def entryTime : Variant → Nat
  | .m175 => 89
  | .m176 => 85
  | .m752 => 14

def startDigits : Variant → List Bool
  | .m752 => []
  | _ => [false,false]

def extra : Variant → List Bool
  | .m752 => [false,true]
  | _ => [false,false,true,false]

abbrev zero : List Bool := [true,true]
abbrev one : List Bool := [true,false]
abbrev zeros : List Bool := [false,false]

def enc : List Bool → List Bool
  | [] => one
  | b::xs => (if b then one else zero) ++ enc xs

def increment : List Bool → List Bool
  | [] => [false]
  | false::xs => true::xs
  | true::xs => false::increment xs

def digits (v : Variant) : Nat → List Bool
  | 0 => startDigits v
  | n+1 => increment (digits v n)

def B (L R : List Bool) : Z0 := ⟨1,zeros++L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def C (v : Variant) (R : List Bool) : Z0 := match v with
  | .m752 => ⟨5,[true],true::R⟩
  | _ => ⟨4,[false],[false,true,true]++R⟩

theorem push (v : Variant) (L R : List Bool) : run0 (table v) (scanTime v)
    (B L (one++R)) = some (B (zeros++L) R) := by cases v <;> rfl

theorem stopScan (v : Variant) (L R : List Bool) : run0 (table v) (scanTime v)
    (B L (zero++R)) = some ⟨1,true::false::false::false::L,R⟩ := by cases v <;> rfl

theorem stopBlank (v : Variant) (L : List Bool) : run0 (table v) 6
    (B L []) = some ⟨1,true::false::false::false::L,[]⟩ := by cases v <;> rfl

theorem returnScan (v : Variant) (L R : List Bool) : run0 (table v) (returnTime v)
    ⟨1,true::false::false::false::L,R⟩ = some (F L (zero++one++R)) := by cases v <;> rfl

theorem pop (v : Variant) (L R : List Bool) : run0 (table v) 2
    (F (zeros++L) R) = some (F L (zero++R)) := by cases v <;> rfl

def carryCost (v : Variant) : List Bool → Nat
  | [] => scanTime v+6+returnTime v+2
  | false::_ => scanTime v+returnTime v
  | true::xs => scanTime v+carryCost v xs+2

theorem carry (v : Variant) (L : List Bool) (xs : List Bool) :
    run0 (table v) (carryCost v xs) (B L (enc xs)) = some (F L (zero++enc (increment xs))) := by
  induction xs generalizing L with
  | nil => exact join0 (join0 (join0 (push v L []) (stopBlank v (zeros++L))) (returnScan v (zeros++L) [])) (pop v L (zero++one))
  | cons b xs ih =>
    cases b with
    | false => exact join0 (stopScan v L (enc xs)) (returnScan v L (enc xs))
    | true => exact join0 (join0 (push v L (enc xs)) (ih (zeros++L))) (pop v L (zero++enc (increment xs)))

theorem begin (v : Variant) (R : List Bool) : run0 (table v) (beginTime v)
    (C v (one++R)) = some (B (extra v) R) := by cases v <;> rfl

theorem stop (v : Variant) (R : List Bool) : run0 (table v) (stopTime v)
    (C v (zero++R)) = some (C v (one++R)) := by cases v <;> rfl

theorem finish (v : Variant) (R : List Bool) : run0 (table v) (finishTime v)
    (F (extra v) (zero++R)) = some (C v (zero++R)) := by cases v <;> rfl

def period (v : Variant) : List Bool → Nat
  | [] => beginTime v+6+returnTime v+finishTime v
  | false::_ => stopTime v
  | true::xs => beginTime v+carryCost v xs+finishTime v

theorem incrementRun (v : Variant) (xs : List Bool) : run0 (table v) (period v xs)
    (C v (enc xs)) = some (C v (enc (increment xs))) := by
  cases xs with
  | nil => exact join0 (join0 (join0 (begin v []) (stopBlank v (extra v))) (returnScan v (extra v) [])) (finish v one)
  | cons b xs =>
    cases b with
    | false => exact stop v (enc xs)
    | true => exact join0 (join0 (begin v (enc xs)) (carry v (extra v) xs)) (finish v (enc (increment xs)))

def family (v : Variant) (n : Nat) : Z0 := C v (enc (digits v n))
def cost (v : Variant) (n : Nat) : Nat := period v (digits v n)
theorem entry (v : Variant) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (family v 0) := by cases v <;> rfl
theorem growth (v : Variant) (n : Nat) : run0 (table v) (cost v n) (family v n) = some (family v (n+1)) := incrementRun v (digits v n)
theorem period_pos (v : Variant) (xs : List Bool) : 0 < period v xs := by cases v <;> cases xs with
  | nil => decide
  | cons b xs => cases b <;> simp [period,beginTime,stopTime,finishTime] <;> omega
theorem positive (v : Variant) (n : Nat) : 0 < cost v n := period_pos v _

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (family v) (entryTime v) (cost v) (entry v) (positive v) (growth v) m hm
#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RB.PairCarry
