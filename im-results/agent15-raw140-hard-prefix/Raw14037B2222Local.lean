import Raw140OrbitCore
namespace Raw14037B2222Local
open BB6BlockFAR Raw140Orbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

theorem erOne (X Y : List Sym) :
    run base 19 (boundary 4 true (S 1::X) (S 1::Y)) =
      some (boundary 4 true (S 1::S 3::X) Y) := by
  have h0 := stepR base 4 4 false (S 1) (S 5) 7 (S 1::X) Y (by rfl)
  have h1 := stepL base 4 3 true (S 1) (S 7) 3 X (S 5::Y) (by rfl)
  have h2 := stepR base 3 4 false (S 5) (S 5) 1 (S 7::X) Y (by rfl)
  have h3 := stepL base 4 4 true (S 7) (S 3) 1 X (S 5::Y) (by rfl)
  have h4 := stepR base 4 4 true (S 5) (S 1) 7 (S 3::X) Y (by rfl)
  exact join (join (join (join h0 h1) h2) h3) h4

theorem erMany (p : Nat) (X Y : List Sym) :
    run base (19*p) (boundary 4 true (S 1::X) (U 1 p ++ Y)) =
      some (boundary 4 true (S 1::(U 3 p ++ X)) Y) := by
  induction p generalizing X with
  | zero => simp [run]
  | succ p ih =>
    have h := join (erOne X (U 1 p ++ Y)) (ih (S 3::X))
    simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons,show 19+19*p=19*(p+1) by omega] using h

theorem first (p : Nat) (X Y : List Sym) :
    run base (22*p+33) (boundary 4 false (S 5::X) (U 1 p ++ S 5::S 2::S 2::Y)) =
      some (boundary 4 false X (U 1 (p+2) ++ S 2::S 3::Y)) := by
  let R := S 5::S 2::S 2::Y
  let Z := U 3 p ++ X
  have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (U 1 p ++ R) (by rfl)
  have h1 := erMany p X R
  have h2 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::Z) (S 2::S 2::Y) (by rfl)
  have h3 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::S 1::Z) (S 2::Y) (by rfl)
  have h4 := stepL base 1 2 true (S 1) (S 5) 1 (S 1::Z) (S 2::S 2::Y) (by rfl)
  have h5 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::S 1::Z) (S 2::Y) (by rfl)
  have h6 := stepR base 3 1 false (S 2) (S 3) 1 (S 6::S 5::S 1::Z) Y (by rfl)
  have h7 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::S 1::Z) (S 3::Y) (by rfl)
  have h8 := stepL base 1 3 false (S 5) (S 2) 3 (S 1::Z) (S 2::S 3::Y) (by rfl)
  have h9 := stepL base 3 0 true (S 1) (S 3) 3 Z (S 2::S 2::S 3::Y) (by rfl)
  have h10 := stepR base 0 4 false (S 2) (S 1) 3 (S 3::Z) (S 2::S 3::Y) (by rfl)
  have h11 := sweepL base 4 (S 3) (S 1) 3 (p+1) X (S 1::S 2::S 3::Y) (by rfl)
  simp only [R,Z,U,List.replicate_succ,List.cons_append,List.append_assoc,Bool.false_eq_true,ite_false,ite_true,rep_cons] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have h := join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons,show 1+19*p+7+1+1+7+1+3+3+3+3+(p+1)*3=22*p+33 by omega] using h

theorem secondEnter (p : Nat) (X Y : List Sym) :
    run base (19*p+12) (boundary 4 false (S 5::X) (U 1 p ++ S 2::S 3::Y)) =
      some (boundary 4 true (S 2::S 5::(U 3 p ++ X)) (S 3::Y)) := by
  let R := S 2::S 3::Y
  let Z := U 3 p ++ X
  have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (U 1 p ++ R) (by rfl)
  have h1 := erMany p X R
  have h2 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::Z) (S 3::Y) (by rfl)
  have h3 := stepL base 1 2 true (S 1) (S 5) 1 Z R (by rfl)
  have h4 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::Z) (S 3::Y) (by rfl)
  have h5 := stepR base 3 4 false (S 3) (S 3) 1 (S 6::S 5::Z) Y (by rfl)
  have h6 := stepL base 4 4 true (S 6) (S 2) 1 (S 5::Z) (S 3::Y) (by rfl)
  simp only [R,Z,U,List.replicate_succ,List.cons_append,List.append_assoc,Bool.false_eq_true,ite_false,ite_true,rep_cons] at h0 h1 h2 h3 h4 h5 h6
  have h := join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6
  simpa only [U,List.cons_append,List.append_assoc,show 1+19*p+1+1+7+1+1=19*p+12 by omega] using h

theorem secondFinish (p : Nat) (X Y : List Sym) :
    run base (3*p+6) (boundary 1 false (S 5::(U 3 (p+1) ++ X)) Y) =
      some (boundary 4 false X (U 1 p ++ S 5::S 2::Y)) := by
  have h0 := stepL base 1 3 false (S 5) (S 2) 3 (S 3::(U 3 p ++ X)) Y (by rfl)
  have h1 := stepL base 3 4 false (S 3) (S 5) 3 (U 3 p ++ X) (S 2::Y) (by rfl)
  have h2 := sweepL base 4 (S 3) (S 1) 3 p X (S 5::S 2::Y) (by rfl)
  have h := join (join h0 h1) h2
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,Bool.false_eq_true,ite_false,ite_true,show 3+3+p*3=3*p+6 by omega] using h

#print axioms first
#print axioms secondEnter
#print axioms secondFinish
end Raw14037B2222Local
