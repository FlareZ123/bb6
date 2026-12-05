import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneRAFrontierPair
open BB6Coverage BB6Coverage.Agent31Pump

/-- 11784 (false) and 11879 (true), differing only in F0's written bit. -/
def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => none
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨v,true,1⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev P : List Bool := [false,false,true,true,false,false,true,true,false,false,true]
abbrev B : List Bool := [true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true]
abbrev T : List Bool := [true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
def entry (v : Bool) : Nat := if v then 1321 else 1521
def cost (v : Bool) : Nat := if v then 1508 else 1734
def home (n : Nat) : Z0 := ⟨4,[true],P++rep B n++T⟩

theorem first (v : Bool) :
    run0 (table v) (entry v) ⟨0,[],[]⟩ = some (home 0) := by
  cases v <;> decide

/-- A literal computation uniform in every untouched right suffix. -/
theorem pump (v : Bool) (R : List Bool) :
    run0 (table v) (cost v) ⟨4,[true],P++R⟩ =
      some ⟨4,[true],P++B++R⟩ := by cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (cost v) (home n) = some (home (n+1)) := by
  simpa only [home,rep,List.append_assoc] using pump v (rep B n++T)

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) home (entry v) (fun _ => cost v) (first v)
    (by intro; cases v <;> decide) (growth v) m hm
end BB6.Agent50OneRAFrontierPair

namespace BB6.Agent50OneRA11784
open BB6Coverage
def table : PartialMachine := BB6.Agent50OneRAFrontierPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent50OneRAFrontierPair.never false m hm
#print axioms never
end BB6.Agent50OneRA11784

namespace BB6.Agent50OneRA11879
open BB6Coverage
def table : PartialMachine := BB6.Agent50OneRAFrontierPair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent50OneRAFrontierPair.never true m hm
#print axioms never
end BB6.Agent50OneRA11879
