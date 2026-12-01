import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRBCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-- Two E0-hole tables with identical four-cell radix counter dynamics.
    v=false: A1=0LC. v=true: A1=1LE. -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => if v then some (some ⟨true,false,4⟩) else some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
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
  ⟨5,x::(O (4*k+3) ++ [false]),R⟩

theorem sweep (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨2,O n ++ [false],R⟩ = some (C (O n ++ R)) := by
  have h := sweepL (table v) 2 [] [] [true] [true] 1
    (by intro L R; rfl) n [false] R
  simpa only [C,O,List.append_nil,List.nil_append,Nat.one_mul] using h

theorem clearX (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (1+(4*k+3)) (F k true R) =
      some (C (O (4*k+3) ++ false::R)) := by
  have h : run0 (table v) 1 (F k true R) =
      some ⟨2,O (4*k+3) ++ [false],false::R⟩ := by rfl
  exact join0 h (sweep v (4*k+3) (false::R))

def yCost (v : Bool) : Nat := if v then 4 else 2

theorem clearY (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (yCost v+(4*k+3+1)) (F k false (true::R)) =
      some (C (O (4*k+3) ++ true::false::R)) := by
  have h : run0 (table v) (yCost v) (F k false (true::R)) =
      some ⟨2,O (4*k+3+1) ++ [false],false::R⟩ := by cases v <;> rfl
  have hh := join0 h (sweep v (4*k+3+1) (false::R))
  rw [ones_add (4*k+3) 1] at hh
  rw [List.append_assoc] at hh
  change run0 (table v) (yCost v+(4*k+3+1)) (F k false (true::R)) = some (C (O (4*k+3) ++ true::false::R)) at hh
  exact hh

theorem advance (v : Bool) (k : Nat) (x : Bool) (R : List Bool) :
    run0 (table v) 4 (F k false (false::true::true::x::R)) =
      some (F (k+1) x R) := by
  have hp : O (4*(k+1)+3) = [true,true,true,true] ++ O (4*k+3) := by
    rw [show 4*(k+1)+3=4+(4*k+3) by omega,ones_add]
    rfl
  unfold F
  rw [hp]
  rfl

def carryCost (v : Bool) : Nat → Nat
  | 0 => 4
  | k+1 => carryCost v k + (1+(4*k+3)) + carryCost v k +
      (yCost v+(4*k+3+1)) + carryCost v k + (1+(4*k+3)) + carryCost v k + 4

/-- Exhaust lower radix-four digits, resetting them to all ones, then
    advance to the next digit. The arbitrary suffix is never examined. -/
theorem carry (v : Bool) (k : Nat) (x : Bool) (R : List Bool) :
    run0 (table v) (carryCost v k) (C (O (4*k+3) ++ x::R)) =
      some (F k x R) := by
  induction k generalizing x R with
  | zero => rfl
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
    have hp : O (4*(k+1)+3) = O (4*k+3) ++ [true,true,true,true] := by
      rw [show 4*(k+1)+3=(4*k+3)+4 by omega,ones_add]
      rfl
    simpa only [carryCost,hp,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) : Z0 := ⟨0,false::(O (4*(n+1)) ++ [false]),[]⟩

theorem prepare (v : Bool) (n : Nat) :
    run0 (table v) 5 (family n) = some ⟨2,O (4*(n+1)+4) ++ [false],[]⟩ := by
  unfold family
  rw [show 4*(n+1)+4=4+4*(n+1) by omega,ones_add]
  rfl

theorem finish (v : Bool) (k : Nat) :
    run0 (table v) 1 (F (k+1) false []) = some (family (k+1)) := by
  have hp : O (4*(k+1+1)) = true::O (4*(k+1)+3) := by
    rw [show 4*(k+1+1)=4*(k+1)+3+1 by omega]
    rfl
  unfold F family
  rw [hp]
  rfl

def epochCost (v : Bool) (n : Nat) : Nat :=
  5+(4*(n+1)+4)+carryCost v (n+1)+(1+(4*(n+1)+3))+carryCost v (n+1)+1

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (epochCost v n) (family n) = some (family (n+1)) := by
  have h1 := join0 (prepare v n) (sweep v (4*(n+1)+4) [])
  have hp : O (4*(n+1)+4) = O (4*(n+1)+3) ++ [true] := by
    rw [show 4*(n+1)+4=4*(n+1)+3+1 by omega,ones_add]
    rfl
  simp only [List.append_nil,hp] at h1
  have h2 := carry v (n+1) true []
  have h3 := clearX v (n+1) []
  have h4 := carry v (n+1) false []
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) (finish v n)

theorem entry (v : Bool) : run0 (table v) 22 ⟨0,[],[]⟩ = some (family 0) := by
  cases v <;> rfl

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 22 (epochCost v) (entry v)
    (by intro n; unfold epochCost; omega) (growth v) m hm

#print axioms carry
#print axioms growth
#print axioms never
namespace ZeroLC
def table := BB6.Agent32Raw30OneLCOneRBCounter.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRBCounter.never false m hm
end ZeroLC
namespace OneLE
def table := BB6.Agent32Raw30OneLCOneRBCounter.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRBCounter.never true m hm
end OneLE
#print axioms ZeroLC.never
#print axioms OneLE.never
end BB6.Agent32Raw30OneLCOneRBCounter
