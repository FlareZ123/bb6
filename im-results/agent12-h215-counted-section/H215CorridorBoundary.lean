import H215PairSuffixPost
namespace H215
/-- Literal short-corridor boundary moves, with unrestricted untouched tails. -/
theorem corridor_boundary_one_odd (l w : Tape) :
  run 14 (A0 (pre [true,true] l) (cons true (Z 1 (V 1 (cons false w))))) =
    some (A0 (pre [true,true] (P 3 l)) (cons false w)) := rfl
theorem corridor_boundary_zero_odd (l w : Tape) :
  run 22 (A0 (pre [true,true] l) (cons true (Z 1 (cons false (Z 2 w))))) =
    some (A0 (pre [true,true] (P 5 l)) (cons true w)) := rfl
theorem corridor_boundary_zero_even (l w : Tape) :
  run 1 (A0 (pre [true,true] l) (cons true (cons false (Z 1 w)))) =
    some (B1 (Ones 3 l) (K w)) := rfl
#print axioms corridor_boundary_one_odd
#print axioms corridor_boundary_zero_odd
#print axioms corridor_boundary_zero_even
end H215
