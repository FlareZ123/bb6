import D2HorizonArithmetic
import BlankD2ThreeRejoins

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 20000

namespace BB6.Agent37D2Horizon
open BB6.Agent37D2Arithmetic BB6.Agent37D2Three
open CryptidBoundary

theorem time3_lower : 10^17585 ≤ time3 := by
  exact Nat.le_trans BB6.Agent37D2HorizonArithmetic.last_b_lower time3_ge_last_b

/-- Authentic D2 survives at least 10^17585 primitive source transitions. -/
theorem D2_no_halt_through (k : Nat) (hk : k ≤ 10^17585) :
    (run k (BB6.Agent36.sourceBlank (2 : Fin 6))).st ≠ 6 :=
  root_D2_no_halt_before_time3 k (Nat.le_trans hk time3_lower)

#print axioms time3_lower
#print axioms D2_no_halt_through
end BB6.Agent37D2Horizon
