import Raw14037Section
namespace Raw14037SectionTail
open BB6BlockFAR Raw140Orbit
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary

/-- Final conversion to the clean B-left section, with both frames arbitrary.
    The induction is the existing Raw14037Section.behindMany. -/
theorem finish (p : Nat) (X Y : List Sym) :
    run base (19*p+9)
      (boundary 4 false (S 5::X) (U 1 p ++ S 5::S 2::Y)) =
      some (boundary 1 false (S 1::S 1::(U 3 p ++ X)) (S 2::Y)) := by
  cases p with
  | zero =>
    have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (S 5::S 2::Y) (by rfl)
    have h1 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::X) (S 2::Y) (by rfl)
    have h2 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::S 1::X) Y (by rfl)
    have h := join (join h0 h1) h2
    simpa only [U,List.replicate_zero,List.nil_append, Bool.false_eq_true,ite_false,ite_true] using h
  | succ n =>
    have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (S 1::(U 1 n ++ S 5::S 2::Y)) (by rfl)
    have h1 := stepR base 4 4 false (S 1) (S 5) 7 (S 1::X) (U 1 n ++ S 5::S 2::Y) (by rfl)
    have h2 := Raw14037Section.behindMany n X (S 5::S 2::Y)
    have h3 := stepL base 4 3 true (S 1) (S 7) 3 (U 3 n ++ X) (S 5::S 5::S 2::Y) (by rfl)
    have h4 := stepR base 3 4 false (S 5) (S 5) 1 (S 7::(U 3 n ++ X)) (S 5::S 2::Y) (by rfl)
    have h5 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 n ++ X) (S 5::S 5::S 2::Y) (by rfl)
    have h6 := stepR base 4 4 true (S 5) (S 1) 7 (S 3::(U 3 n ++ X)) (S 5::S 2::Y) (by rfl)
    have h7 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::S 3::(U 3 n ++ X)) (S 2::Y) (by rfl)
    have h8 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::S 1::S 3::(U 3 n ++ X)) Y (by rfl)
    have h := join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8
    simpa only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,ite_true,
      show 1+7+19*n+3+1+1+7+7+1=19*(n+1)+9 by omega] using h
#print axioms finish
end Raw14037SectionTail
