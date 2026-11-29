import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RB.M711
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | _,_ => none
abbrev zero : List Bool := [true,true]
abbrev one : List Bool := [false,true]
abbrev zeros : List Bool := [false,false]
abbrev pref : List Bool := [true,true,true]

def enc : List Bool → List Bool
  | [] => []
  | b::xs => (if b then one else zero) ++ enc xs

def increment : List Bool → List Bool
  | [] => [false]
  | false::xs => true::xs
  | true::xs => false::increment xs

def digits : Nat → List Bool
  | 0 => []
  | n+1 => increment (digits n)

def D (L R : List Bool) : Z0 := ⟨3,true::false::false::L,R⟩
def E (R : List Bool) : Z0 := ⟨4,[true,false,true],true::R⟩

theorem push (L R : List Bool) : run0 table 2 (D L (one++R)) = some (D (zeros++L) R) := by rfl
theorem stop (L R : List Bool) : run0 table 11 (D L (zero++R)) = some ⟨3,L,pref++one++R⟩ := by rfl
theorem stopBlank (L : List Bool) : run0 table 7 (D L []) = some ⟨3,L,pref++zero⟩ := by rfl
theorem pop (L R : List Bool) : run0 table 2 ⟨3,zeros++L,R⟩ = some ⟨3,L,zero++R⟩ := by rfl

def carryCost : List Bool → Nat
  | [] => 7
  | false::_ => 11
  | true::xs => 2+carryCost xs+2

theorem carry (L : List Bool) (xs : List Bool) : run0 table (carryCost xs) (D L (enc xs)) = some ⟨3,L,pref++enc (increment xs)⟩ := by
  induction xs generalizing L with
  | nil => exact stopBlank L
  | cons b xs ih =>
    cases b with
    | false => exact stop L (enc xs)
    | true => exact join0 (join0 (push L (enc xs)) (ih (zeros++L))) (pop L (pref++enc (increment xs)))

theorem begin (R : List Bool) : run0 table 11 (E (one++R)) = some (D [false,true,true] R) := by rfl
theorem finish (R : List Bool) : run0 table 2 ⟨3,[false,true,true],pref++R⟩ = some (E (zero++R)) := by rfl
theorem firstStop (R : List Bool) : run0 table 20 (E (zero++R)) = some (E (one++R)) := by rfl
theorem firstBlank : run0 table 16 (E []) = some (E zero) := by rfl

def period : List Bool → Nat
  | [] => 16
  | false::_ => 20
  | true::xs => 11+carryCost xs+2

theorem incrementRun (xs : List Bool) : run0 table (period xs) (E (enc xs)) = some (E (enc (increment xs))) := by
  cases xs with
  | nil => exact firstBlank
  | cons b xs =>
    cases b with
    | false => exact firstStop (enc xs)
    | true => exact join0 (join0 (begin (enc xs)) (carry [false,true,true] xs)) (finish (enc (increment xs)))
def family (n : Nat) : Z0 := E (enc (digits n))
def cost (n : Nat) : Nat := period (digits n)
theorem entry : run0 table 6 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := incrementRun (digits n)
theorem period_pos (xs : List Bool) : 0 < period xs := by cases xs with
  | nil => decide
  | cons b xs => cases b <;> simp [period] <;> omega
theorem positive (n : Nat) : 0 < cost n := period_pos _
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 6 cost entry positive growth m hm
#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RB.M711
