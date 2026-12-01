import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRARadix
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | base | f | a

def table (v : V) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with | .a => some (some ⟨true,false,4⟩) | _ => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => match v with | .f => some (some ⟨true,false,3⟩) | _ => some (some ⟨false,false,2⟩)
  | _,_ => none

def O (n : Nat) : List Bool := rep [true] n

theorem ones_add (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true :: O (a+b) = true :: (O a ++ O b)
    rw [ih]

def C (R : List Bool) : Z0 := ⟨2,[false],R⟩
def F (k : Nat) (x : Bool) (R : List Bool) : Z0 :=
  ⟨5,x::(O (4*k+4) ++ [false]),R⟩

theorem sweep (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨2,O n ++ [false],R⟩ = some (C (O n ++ R)) := by
  have h := sweepL (table v) 2 [] [] [true] [true] 1
    (by intro L R; cases v <;> rfl) n [false] R
  simpa only [C,O,List.append_nil,List.nil_append,Nat.one_mul] using h

def xCost (v : V) : Nat := match v with | .f => 3 | _ => 1

theorem clearX (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (xCost v+(4*k+4)) (F k true R) =
      some (C (O (4*k+4) ++ false::R)) := by
  have h : run0 (table v) (xCost v) (F k true R) =
      some ⟨2,O (4*k+4) ++ [false],false::R⟩ := by cases v <;> rfl
  exact join0 h (sweep v (4*k+4) (false::R))

def yCost (v : V) : Nat := match v with | .a => 4 | _ => 2

theorem clearY (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (yCost v+(4*k+4+1)) (F k false (true::R)) =
      some (C (O (4*k+4) ++ true::false::R)) := by
  have h : run0 (table v) (yCost v) (F k false (true::R)) =
      some ⟨2,O (4*k+4+1) ++ [false],false::R⟩ := by cases v <;> rfl
  have hh := join0 h (sweep v (4*k+4+1) (false::R))
  rw [ones_add (4*k+4) 1] at hh
  rw [List.append_assoc] at hh
  change run0 (table v) (yCost v+(4*k+4+1)) (F k false (true::R)) = some (C (O (4*k+4) ++ true::false::R)) at hh
  exact hh

theorem advance (v : V) (k : Nat) (x : Bool) (R : List Bool) :
    run0 (table v) 4 (F k false (false::true::true::x::R)) =
      some (F (k+1) x R) := by
  have hp : O (4*(k+1)+4) = [true,true,true,true] ++ O (4*k+4) := by
    rw [show 4*(k+1)+4=4+(4*k+4) by omega,ones_add]
    rfl
  unfold F
  rw [hp]
  cases v <;> rfl

def baseCost (v : V) : Nat := match v with | .a => 11 | _ => 9

def carryCost (v : V) : Nat → Nat
  | 0 => baseCost v
  | k+1 => carryCost v k + (xCost v+(4*k+4)) + carryCost v k +
      (yCost v+(4*k+4+1)) + carryCost v k + (xCost v+(4*k+4)) + carryCost v k + 4

/-- Exhaust lower radix-four digits, resetting them to all ones, then
    advance to the next digit. The arbitrary suffix is never examined. -/
theorem carry (v : V) (k : Nat) (x : Bool) (R : List Bool) :
    run0 (table v) (carryCost v k) (C (O (4*k+4) ++ x::R)) =
      some (F k x R) := by
  induction k generalizing x R with
  | zero => cases v <;> rfl
  | succ k ih =>
    have h1 := ih true (true::true::true::x::R)
    have h2 := clearX v k (true::true::true::x::R)
    have h3 := ih false (true::true::true::x::R)
    have h4 := clearY v k (true::true::x::R)
    have h5 := ih true (false::true::true::x::R)
    have h6 := clearX v k (false::true::true::x::R)
    have h7 := ih false (false::true::true::x::R)
    have h8 := advance v k x R
    have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8
    have hp : O (4*(k+1)+4) = O (4*k+4) ++ [true,true,true,true] := by
      rw [show 4*(k+1)+4=(4*k+4)+4 by omega,ones_add]
      rfl
    simpa only [carryCost,hp,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) : Z0 := C (O (4*(n+1)+4) ++ [true])

theorem finish (v : V) (k : Nat) :
    run0 (table v) (6+(4*k+9)) (F k false []) =
      some (C (O (4*k+9))) := by
  have hp : O (4*k+9) = [true,true,true,true,true] ++ O (4*k+4) := by
    rw [show 4*k+9=5+(4*k+4) by omega,ones_add]
    rfl
  have h : run0 (table v) 6 (F k false []) =
      some ⟨2,O (4*k+9) ++ [false],[]⟩ := by
    rw [hp]
    cases v <;> rfl
  simpa only [List.append_nil] using join0 h (sweep v (4*k+9) [])

def epochCost (v : V) (n : Nat) : Nat :=
  carryCost v (n+1)+(xCost v+(4*(n+1)+4))+carryCost v (n+1)+(6+(4*(n+1)+9))

theorem growth (v : V) (n : Nat) :
    run0 (table v) (epochCost v n) (family n) = some (family (n+1)) := by
  have h1 := carry v (n+1) true []
  have h2 := clearX v (n+1) []
  have h3 := carry v (n+1) false []
  have h4 := finish v (n+1)
  have hp : O (4*(n+1)+9) = O (4*(n+1+1)+4) ++ [true] := by
    rw [show 4*(n+1)+9=4*(n+1+1)+4+1 by omega,ones_add]
    rfl
  rw [hp] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4

def entryTime (v : V) : Nat := match v with | .a => 35 | _ => 33

theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (family 0) := by
  cases v <;> rfl

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family (entryTime v) (epochCost v) (entry v)
    (by intro n; unfold epochCost; omega) (growth v) m hm

namespace R0
def table := BB6.Agent32Raw30OneLCOneRARadix.table V.base
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRARadix.never V.base m hm
#print axioms never
end R0

namespace R1
def table := BB6.Agent32Raw30OneLCOneRARadix.table V.f
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRARadix.never V.f m hm
#print axioms never
end R1

namespace R2
def table := BB6.Agent32Raw30OneLCOneRARadix.table V.a
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRARadix.never V.a m hm
#print axioms never
end R2
end BB6.Agent32Raw30OneLCOneRARadix
