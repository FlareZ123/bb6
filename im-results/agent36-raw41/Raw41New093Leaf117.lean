import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child093Leaf117
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def P : List Bool := [false,true,true,true,true,true,true,false]
def O : List Bool := [true,true,true,true,true,true,true,true]
def B (l : List Bool) : Z0 := ⟨1,P++l,[]⟩

/-- The 294-step return is uniform over every untouched suffix. -/
theorem push (L : List Bool) : run0 table 294 (B L) = some (B (O++L)) := by rfl

def family (n : Nat) : Z0 := B (rep O n ++ [true,true,true,true,true,true,true,true])

theorem growth (n : Nat) : run0 table 294 (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.append_assoc] using push (rep O n ++ [true,true,true,true,true,true,true,true])

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 315 (fun _ => 294) _ _ growth m hm
  · rfl
  · intro n; omega
#print axioms push
#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child093Leaf117
