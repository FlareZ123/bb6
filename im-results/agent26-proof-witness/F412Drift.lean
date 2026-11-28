import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412Drift
open BB6Coverage BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
/-- A1=0LD, F0=1LD, B1=1LF; E1 is the only unspecified transition. -/
def p : PartialMachine :=
  refine (refine (fChild (6 : Fin 9) ⟨false,false,3⟩)
    (5,false) (some ⟨true,false,3⟩)) (1,true) (some ⟨true,false,5⟩)
def frontWord : List Bool := [true,true,false,true,true,true,true,true,true]
def block : List Bool := [false,true,true,false]
def C (n : Nat) : Z0 := ⟨2,[false,true],frontWord ++ rep block (n+1)⟩
theorem entry : run0 p 123 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem arbitrary_tail (R : List Bool) :
    run0 p 92 ⟨2,[false,true],frontWord ++ R⟩ =
      some ⟨2,[false,true],frontWord ++ (block ++ R)⟩ := by rfl
theorem growth (n : Nat) : run0 p 92 (C n) = some (C (n+1)) :=
  arbitrary_tail (rep block (n+1))
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 123 (fun _ => 92) entry (by intro; decide) growth m hm
theorem cover (B : Nat) (m : Machine) (hm : compatible p m) : WeightedBound B m :=
  weighted_never B m (never m hm)
#print axioms entry
#print axioms arbitrary_tail
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent26F412Drift
