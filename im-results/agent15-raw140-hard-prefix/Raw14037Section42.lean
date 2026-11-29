import Raw140OrbitCore
namespace Raw14037Section42
open BB6BlockFAR Raw140Orbit
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary

theorem one (X Y : List Sym) :
    run base 19 (boundary 4 true (S 1::X) (S 1::Y)) =
      some (boundary 4 true (S 1::S 3::X) Y) := by
  have h0 := stepR base 4 4 false (S 1) (S 5) 7 (S 1::X) Y (by rfl)
  have h1 := stepL base 4 3 true (S 1) (S 7) 3 X (S 5::Y) (by rfl)
  have h2 := stepR base 3 4 false (S 5) (S 5) 1 (S 7::X) Y (by rfl)
  have h3 := stepL base 4 4 true (S 7) (S 3) 1 X (S 5::Y) (by rfl)
  have h4 := stepR base 4 4 true (S 5) (S 1) 7 (S 3::X) Y (by rfl)
  exact join (join (join (join h0 h1) h2) h3) h4

theorem many (n : Nat) (X Y : List Sym) :
    run base (19*n) (boundary 4 true (S 1::X) (U 1 n ++ Y)) =
      some (boundary 4 true (S 1::(U 3 n ++ X)) Y) := by
  induction n generalizing X Y with
  | zero => simp [U,run]
  | succ n ih =>
    have h0 := ih X (S 1::Y)
    have h1 := one (U 3 n ++ X) Y
    have h := join h0 h1
    have hIn : U 1 (n+1) ++ Y = U 1 n ++ S 1::Y := by
      simp only [U,List.replicate_succ',List.singleton_append,List.append_assoc]
    have hOut : U 3 (n+1) ++ X = S 3::(U 3 n ++ X) := by
      simp only [U,List.replicate_succ,List.cons_append]
    simpa only [hIn,hOut,show 19*n+19=19*(n+1) by omega] using h

theorem collect (n : Nat) (X Y : List Sym) :
    run base (19*n+1) (boundary 4 false (S 5::X) (U 1 n ++ Y)) =
      some (boundary 4 true (S 1::(U 3 n ++ X)) Y) := by
  have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (U 1 n ++ Y) (by rfl)
  have h1 := many n X Y
  simpa only [show 1+19*n=19*n+1 by omega] using join h0 h1

theorem stage42 (p : Nat) (X : List Sym) :
    run base (22*p+31) (boundary 4 false (S 5::X) (U 1 p ++ [S 5,S 4,S 2])) =
      some (boundary 4 false X (U 1 (p+2) ++ [S 5,S 2])) := by
  let Z := U 3 p ++ X
  have h0 := collect p X [S 5,S 4,S 2]
  have h1 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::Z) [S 4,S 2] (by rfl)
  have h2 := stepR base 4 1 false (S 4) (S 4) 1 (S 1::S 1::Z) [S 2] (by rfl)
  have h3 := stepL base 1 2 true (S 1) (S 5) 1 (S 1::Z) [S 4,S 2] (by rfl)
  have h4 := stepR base 2 3 false (S 4) (S 6) 3 (S 5::S 1::Z) [S 2] (by rfl)
  have h5 := stepL base 3 3 false (S 5) (S 4) 3 (S 1::Z) [S 6,S 2] (by rfl)
  have h6 := stepL base 3 0 true (S 1) (S 3) 3 Z [S 4,S 6,S 2] (by rfl)
  have h7 := stepR base 0 0 true (S 4) (S 3) 3 (S 3::Z) [S 6,S 2] (by rfl)
  have h8 := stepR base 0 4 false (S 6) (S 5) 3 (S 3::S 3::Z) [S 2] (by rfl)
  have h9 := sweepL base 4 (S 3) (S 1) 3 (p+2) X [S 5,S 2] (by rfl)
  simp only [Z,U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Z,U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true]
  have h := join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  simpa only [show 19*p+1+7+1+1+3+3+3+3+3+(p+2)*3=22*p+31 by omega] using h

theorem stage2 (p : Nat) (X : List Sym) :
    run base (22*p+33) (boundary 4 false (S 5::X) (U 1 p ++ [S 5,S 2])) =
      some (boundary 4 false X (U 1 (p+2) ++ [S 2,S 1])) := by
  let Z := U 3 p ++ X
  have h0 := collect p X [S 5,S 2]
  have h1 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::Z) [S 2] (by rfl)
  have h2 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::S 1::Z) [] (by rfl)
  have h3 := stepL base 1 2 true (S 1) (S 5) 1 (S 1::Z) [S 2] (by rfl)
  have h4 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::S 1::Z) [] (by rfl)
  have h5 := stepR base 3 1 false (S 0) (S 1) 1 (S 6::S 5::S 1::Z) [] (by rfl)
  have h6 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::S 1::Z) [S 1] (by rfl)
  have h7 := stepL base 1 3 false (S 5) (S 2) 3 (S 1::Z) [S 2,S 1] (by rfl)
  have h8 := stepL base 3 0 true (S 1) (S 3) 3 Z [S 2,S 2,S 1] (by rfl)
  have h9 := stepR base 0 4 false (S 2) (S 1) 3 (S 3::Z) [S 2,S 1] (by rfl)
  have h10 := sweepL base 4 (S 3) (S 1) 3 (p+1) X [S 1,S 2,S 1] (by rfl)
  simp only [Z,U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true,Szero,right_zero,rep_cons] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Z,U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true,Szero,right_zero,rep_cons]
  have h := join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  simpa only [show 19*p+1+7+1+1+7+1+3+3+3+3+(p+1)*3=22*p+33 by omega,rep_cons] using h

theorem stage21 (p : Nat) (X : List Sym) :
    run base (22*(p+1)+25) (boundary 4 false (S 5::X) (U 1 (p+1) ++ [S 2,S 1])) =
      some (boundary 4 false X (U 1 p ++ [S 5,S 2,S 1,S 5])) := by
  let Z := U 3 (p+1) ++ X
  have h0 := collect (p+1) X [S 2,S 1]
  have h1 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::Z) [S 1] (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 Z [S 2,S 1] (by rfl)
  have h3 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::Z) [S 1] (by rfl)
  have h4 := stepR base 3 4 false (S 1) (S 1) 1 (S 6::S 5::Z) [] (by rfl)
  have h5 := stepL base 4 4 true (S 6) (S 2) 1 (S 5::Z) [S 1] (by rfl)
  have h6 := stepR base 4 4 false (S 1) (S 5) 7 (S 2::S 5::Z) [] (by rfl)
  have h7 := stepL base 4 1 false (S 2) (S 1) 3 (S 5::Z) [S 5] (by rfl)
  have h8 := stepL base 1 3 false (S 5) (S 2) 3 Z [S 1,S 5] (by rfl)
  have h9 := stepL base 3 4 false (S 3) (S 5) 3 (U 3 p ++ X) [S 2,S 1,S 5] (by rfl)
  have h10 := sweepL base 4 (S 3) (S 1) 3 p X [S 5,S 2,S 1,S 5] (by rfl)
  simp only [Z,U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Z,U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true]
  have h := join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  simpa only [show 19*(p+1)+1+1+1+7+1+1+7+3+3+3+p*3=22*(p+1)+25 by omega] using h

/-- Generic 42 terminal normalization, consuming exactly three five-blocks. -/
theorem normalize (p : Nat) (X : List Sym) :
    run base (66*p+221) (boundary 4 false (S 5::S 5::S 5::X) (U 1 p ++ [S 5,S 4,S 2])) =
      some (boundary 4 false X (U 1 (p+3) ++ [S 5,S 2,S 1,S 5])) := by
  have h0 := stage42 p (S 5::S 5::X)
  have h1 := stage2 (p+2) (S 5::X)
  have h2 := stage21 (p+3) X
  have h := join (join h0 h1) h2
  simpa only [show p+2+2=p+3+1 by omega,show 22*p+31+(22*(p+2)+33)+(22*(p+3+1)+25)=66*p+221 by omega] using h
#print axioms normalize
end Raw14037Section42
