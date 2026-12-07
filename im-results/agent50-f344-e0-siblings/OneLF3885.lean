import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneLF3885
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact frozen leaf 1RB0RC0LA1RA1LD0RB1LE---1LF0LC1LA0RC. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

abbrev P : List Bool := [false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true]
abbrev B : List Bool := [true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false]
abbrev T : List Bool := [true,false,false,true,false,false,false,false]
def home (n : Nat) : Z0 := ⟨0,P++rep B n++T,[]⟩

theorem first : run0 table 2778 ⟨0,[],[]⟩ = some (home 0) := by decide

/-- Arbitrary untouched left suffix, not a finite-prefix observation. -/
theorem pump (L : List Bool) :
    run0 table 9407 ⟨0,P++L,[]⟩ = some ⟨0,P++B++L,[]⟩ := by rfl

theorem growth (n : Nat) :
    run0 table 9407 (home n) = some (home (n+1)) := by
  simpa only [home,rep,List.append_assoc] using pump (rep B n++T)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table home 2778 (fun _ => 9407) first
    (by intro; decide) growth m hm

#print axioms first
#print axioms pump
#print axioms never
end BB6.Agent50OneLF3885
