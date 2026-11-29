import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLBRecursiveGrowth
open BB6Coverage BB6Coverage.Agent31Pump

/-- The eleven A1-hole tables share this core. F0 changes only the entry
    and, for 0LE, the terminal macro; the doubling recursion is uniform. -/
def table (b : Bool) (f : Move) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨b,false,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some f)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def payload (n : Nat) (S : List Bool) := rep [true,true,false] n ++ S

def rightWord (b : Bool) (n : Nat) (S : List Bool) :=
  b::true::false::payload n S

def prepCost (b : Bool) : Nat := if b then 7 else 9
def finishCost (b : Bool) : Nat := if b then 5 else 7

def taskCost (b : Bool) (d : Nat) : Nat → Nat
  | 0 => d
  | n+1 => 3 + taskCost b d n + prepCost b + taskCost b d n + finishCost b

theorem scan (b : Bool) (f : Move) (L R : List Bool) :
    run0 (table b f) 3 ⟨2,false::L,true::true::false::R⟩ =
      some ⟨2,false::false::false::false::L,R⟩ := by rfl

theorem prep (b : Bool) (f : Move) (L R : List Bool) :
    run0 (table b f) (prepCost b) ⟨0,false::false::L,b::true::false::R⟩ =
      some ⟨2,false::false::false::false::true::L,R⟩ := by cases b <;> rfl

theorem finish (b : Bool) (f : Move) (L R : List Bool) :
    run0 (table b f) (finishCost b) ⟨0,false::true::false::L,b::true::false::R⟩ =
      some ⟨0,L,b::true::false::true::true::false::R⟩ := by cases b <;> rfl

theorem outerPrep (b : Bool) (f : Move) (R : List Bool) :
    run0 (table b f) (prepCost b) ⟨0,[],b::true::false::R⟩ =
      some ⟨2,[false,false,false,false,true],R⟩ := by cases b <;> rfl

theorem outerFinish (b : Bool) (f : Move) (R : List Bool) :
    run0 (table b f) (finishCost b) ⟨0,[false,true],b::true::false::R⟩ =
      some ⟨0,[],b::true::false::true::true::false::R⟩ := by cases b <;> rfl

/-- A single terminal calculation with an arbitrary untouched left tail
    suffices for the entire recursively nested family. -/
theorem task (b : Bool) (f : Move) (S : List Bool) (d : Nat)
    (base : ∀ L : List Bool,
      run0 (table b f) d ⟨2,false::false::false::false::L,S⟩ =
        some ⟨0,false::L,b::true::false::S⟩)
    (n : Nat) (L : List Bool) :
    run0 (table b f) (taskCost b d n) ⟨2,false::false::false::false::L,payload n S⟩ =
      some ⟨0,false::L,rightWord b n S⟩ := by
  induction n generalizing L with
  | zero => simpa [payload,rightWord,taskCost,rep] using base L
  | succ n ih =>
    have h1 := scan b f (false::false::false::L) (payload n S)
    have h2 := ih (false::false::false::L)
    have h3 := prep b f (false::false::L) (payload n S)
    have h4 := ih (true::false::false::L)
    have h5 := finish b f (false::L) (payload n S)
    have h12 := join0 h1 h2
    have h123 := join0 h12 h3
    have h1234 := join0 h123 h4
    have h := join0 h1234 h5
    exact h

def family (b : Bool) (S : List Bool) (n : Nat) : Z0 := ⟨0,[],rightWord b n S⟩

def cost (b : Bool) (d n : Nat) := prepCost b + taskCost b d n + finishCost b

theorem growth (b : Bool) (f : Move) (S : List Bool) (d : Nat)
    (base : ∀ L : List Bool,
      run0 (table b f) d ⟨2,false::false::false::false::L,S⟩ =
        some ⟨0,false::L,b::true::false::S⟩)
    (n : Nat) : run0 (table b f) (cost b d n) (family b S n) =
      some (family b S (n+1)) := by
  exact join0 (join0 (outerPrep b f (payload n S)) (task b f S d base n [true]))
    (outerFinish b f (payload n S))

theorem regularBase (b : Bool) (f : Move) (R L : List Bool) :
    run0 (table b f) (if b then 25 else 29) ⟨2,false::false::false::false::L,true::true::true::R⟩ =
      some ⟨0,false::L,b::true::false::true::true::true::R⟩ := by cases b <;> rfl

def specialSuffix := [true,false,true,true,false,true,true,true]

theorem specialBase (b : Bool) (L : List Bool) :
    run0 (table b ⟨false,false,4⟩) (if b then 17 else 93)
      ⟨2,false::false::false::false::L,specialSuffix⟩ =
      some ⟨0,false::L,b::true::false::specialSuffix⟩ := by cases b <;> rfl

theorem never_of_entry (b : Bool) (f : Move) (S : List Bool) (d e : Nat)
    (base : ∀ L : List Bool,
      run0 (table b f) d ⟨2,false::false::false::false::L,S⟩ =
        some ⟨0,false::L,b::true::false::S⟩)
    (entry : run0 (table b f) e ⟨0,[],[]⟩ = some (family b S 0))
    (m : Machine) (hm : compatible (table b f) m) : NeverHalts m :=
  never_of_growth (table b f) (family b S) e (cost b d) entry
    (by intro n; cases b <;> simp [cost,prepCost,finishCost] <;> omega)
    (growth b f S d base) m hm

namespace L03
-- 1RB---1RC1LE0RD1LB1LB0RF0LA0LB0LE0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table false ⟨false,false,4⟩
def suffix : List Bool := [true,false,true,true,false,true,true,true]
theorem entry : run0 table 142 ⟨0,[],[]⟩ = some (family false suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost false 93 n) (family false suffix n) =
    some (family false suffix (n+1)) :=
  growth false ⟨false,false,4⟩ suffix 93 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry false ⟨false,false,4⟩ suffix 93 142 (by intro L; rfl) entry m hm
#print axioms never
end L03

namespace L04
-- 1RB---1RC1LE0RD1LB1LB0RF0LA0LB0RC0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table false ⟨false,true,2⟩
def suffix : List Bool := [true,true,true,true,false,true,true,true]
theorem entry : run0 table 110 ⟨0,[],[]⟩ = some (family false suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost false 29 n) (family false suffix n) =
    some (family false suffix (n+1)) :=
  growth false ⟨false,true,2⟩ suffix 29 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry false ⟨false,true,2⟩ suffix 29 110 (by intro L; rfl) entry m hm
#print axioms never
end L04

namespace L05
-- 1RB---1RC1LE0RD1LB1LB0RF0LA0LB1LD0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table false ⟨true,false,3⟩
def suffix : List Bool := [true,true,true,true,true,false,true,true,true]
theorem entry : run0 table 119 ⟨0,[],[]⟩ = some (family false suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost false 29 n) (family false suffix n) =
    some (family false suffix (n+1)) :=
  growth false ⟨true,false,3⟩ suffix 29 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry false ⟨true,false,3⟩ suffix 29 119 (by intro L; rfl) entry m hm
#print axioms never
end L05

namespace L06
-- 1RB---1RC1LE0RD1LB1LB0RF0LA0LB1LE0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table false ⟨true,false,4⟩
def suffix : List Bool := [true,true,true,true,false,true,true,true]
theorem entry : run0 table 106 ⟨0,[],[]⟩ = some (family false suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost false 29 n) (family false suffix n) =
    some (family false suffix (n+1)) :=
  growth false ⟨true,false,4⟩ suffix 29 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry false ⟨true,false,4⟩ suffix 29 106 (by intro L; rfl) entry m hm
#print axioms never
end L06

namespace L07
-- 1RB---1RC1LE0RD1LB1LB0RF0LA0LB1LF0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table false ⟨true,false,5⟩
def suffix : List Bool := [true,true,true,true,true,true,true,false,true,true,true]
theorem entry : run0 table 127 ⟨0,[],[]⟩ = some (family false suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost false 29 n) (family false suffix n) =
    some (family false suffix (n+1)) :=
  growth false ⟨true,false,5⟩ suffix 29 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry false ⟨true,false,5⟩ suffix 29 127 (by intro L; rfl) entry m hm
#print axioms never
end L07

namespace L08
-- 1RB---1RC1LE0RD1LB1LB0RF0LA0LB1RC0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table false ⟨true,true,2⟩
def suffix : List Bool := [true,true,true,true,false,true,true,true]
theorem entry : run0 table 108 ⟨0,[],[]⟩ = some (family false suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost false 29 n) (family false suffix n) =
    some (family false suffix (n+1)) :=
  growth false ⟨true,true,2⟩ suffix 29 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry false ⟨true,true,2⟩ suffix 29 108 (by intro L; rfl) entry m hm
#print axioms never
end L08

namespace L09
-- 1RB---1RC1LE0RD1LB1LB0RF1LA0LB0LE0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table true ⟨false,false,4⟩
def suffix : List Bool := [true,false,true,true,false,true,true,true]
theorem entry : run0 table 90 ⟨0,[],[]⟩ = some (family true suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost true 17 n) (family true suffix n) =
    some (family true suffix (n+1)) :=
  growth true ⟨false,false,4⟩ suffix 17 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry true ⟨false,false,4⟩ suffix 17 90 (by intro L; rfl) entry m hm
#print axioms never
end L09

namespace L10
-- 1RB---1RC1LE0RD1LB1LB0RF1LA0LB0RC0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table true ⟨false,true,2⟩
def suffix : List Bool := [true,true,true,true,false,true,true,true]
theorem entry : run0 table 94 ⟨0,[],[]⟩ = some (family true suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost true 25 n) (family true suffix n) =
    some (family true suffix (n+1)) :=
  growth true ⟨false,true,2⟩ suffix 25 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry true ⟨false,true,2⟩ suffix 25 94 (by intro L; rfl) entry m hm
#print axioms never
end L10

namespace L11
-- 1RB---1RC1LE0RD1LB1LB0RF1LA0LB1LE0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table true ⟨true,false,4⟩
def suffix : List Bool := [true,true,true,true,false,true,true,true]
theorem entry : run0 table 90 ⟨0,[],[]⟩ = some (family true suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost true 25 n) (family true suffix n) =
    some (family true suffix (n+1)) :=
  growth true ⟨true,false,4⟩ suffix 25 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry true ⟨true,false,4⟩ suffix 25 90 (by intro L; rfl) entry m hm
#print axioms never
end L11

namespace L12
-- 1RB---1RC1LE0RD1LB1LB0RF1LA0LB1LF0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table true ⟨true,false,5⟩
def suffix : List Bool := [true,true,true,true,true,true,true,false,true,true,true]
theorem entry : run0 table 109 ⟨0,[],[]⟩ = some (family true suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost true 25 n) (family true suffix n) =
    some (family true suffix (n+1)) :=
  growth true ⟨true,false,5⟩ suffix 25 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry true ⟨true,false,5⟩ suffix 25 109 (by intro L; rfl) entry m hm
#print axioms never
end L12

namespace L13
-- 1RB---1RC1LE0RD1LB1LB0RF1LA0LB1RC0RC
def table : PartialMachine := BB6.Agent32Raw30OneLBRecursiveGrowth.table true ⟨true,true,2⟩
def suffix : List Bool := [true,true,true,true,false,true,true,true]
theorem entry : run0 table 92 ⟨0,[],[]⟩ = some (family true suffix 0) := by rfl
theorem recurrence (n : Nat) : run0 table (cost true 25 n) (family true suffix n) =
    some (family true suffix (n+1)) :=
  growth true ⟨true,true,2⟩ suffix 25 (by intro L; rfl) n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_entry true ⟨true,true,2⟩ suffix 25 92 (by intro L; rfl) entry m hm
#print axioms never
end L13

#print axioms growth
#print axioms never_of_entry
end BB6.Agent32Raw30OneLBRecursiveGrowth
