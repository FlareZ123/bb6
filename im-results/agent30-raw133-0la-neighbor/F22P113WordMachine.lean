import F22P113WordMachineCore
import F22P113WordCert
namespace BB6.Agent10F22P113WordMachine
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent10F22P113WordSafety
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_cert cert checked blankOK (by rw [descSize]; decide) popEndOK
    ((accept_iff _ _ _).mp initOK) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms never
#print axioms cover
end BB6.Agent10F22P113WordMachine
