import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace BB6.Agent38Raw44B10LB7779
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/- v=false: 77, 1RB---_1RC0LB_0RD0RE_1LD1LB_0RF0LA_1LE1RA.
   v=true: 79, 1RB---_1RC0LB_0RD0RE_1LD1LB_0RF0LB_1LE1RA.
   Both leave A1 unspecified. -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => if v then some (some ⟨false,false,1⟩) else some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev B : List Bool := [false,true,true,true]
abbrev T : List Bool := [true,true,true]
def pref (v : Bool) : List Bool := [true]++rep [false] (if v then 14 else 16)
def tail (v : Bool) : List Bool :=
  if v then B++rep [false] 4++T++[false,false]++T
  else B++rep [false] 10++T
def entryCost (v : Bool) : Nat := if v then 627 else 553
def period (v : Bool) : Nat := if v then 168 else 156
def stage (v : Bool) (n : Nat) : Z0 :=
  ⟨4,[true,false,true],pref v++rep B n++tail v⟩

/-- Definitional finite computation for *arbitrary* untouched right tail. -/
theorem insert (v : Bool) (R : List Bool) :
    run0 (table v) (period v) ⟨4,[true,false,true],pref v++R⟩ =
      some ⟨4,[true,false,true],pref v++B++R⟩ :=
  by cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (period v) (stage v n) = some (stage v (n+1)) := by
  simpa only [stage,rep,List.append_assoc] using insert v (rep B n++tail v)

theorem entry (v : Bool) :
    run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (stage v 0) :=
  by cases v <;> decide

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (stage v) (entryCost v) (fun _ => period v) (entry v)
    (by intro k; cases v <;> decide) (growth v) m hm

theorem cover (v : Bool) (b : Nat) : Cover (WeightedBound b) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never b m (never v m hm)

#print axioms insert
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10LB7779
