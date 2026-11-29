import D2Arithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace BB6.Agent37D2HorizonArithmetic
open BB6.Agent37D2Arithmetic
/-- The final B macro alone certifies an enormous lower bound on the
    completed source time, once composed with the source reentry theorem. -/
theorem last_b_lower : 10^17585 ≤ 12*(8*t3+1)*(8*t3+1)+49*(8*t3+1)+40 := by decide
#print axioms last_b_lower
end BB6.Agent37D2HorizonArithmetic
