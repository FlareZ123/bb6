import Raw140OrbitCore
namespace Raw14037B2222Exit
open BB6BlockFAR Raw140Orbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

theorem depleted (Y : List Sym) :
    run base 48 (boundary 4 false [] (S 1::S 1::Y)) =
      some (boundary 3 false [] (S 4::S 4::S 4::S 0::Y)) := by
  have h0 := stepL base 4 3 true (S 0) (S 6) 3 [] (S 1::S 1::Y) (by rfl)
  have h1 := stepR base 3 4 false (S 1) (S 1) 1 [S 6] (S 1::Y) (by rfl)
  have h2 := stepL base 4 4 true (S 6) (S 2) 1 [] (S 1::S 1::Y) (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 [S 2] (S 1::Y) (by rfl)
  have h4 := stepL base 4 1 false (S 2) (S 1) 3 [] (S 5::S 1::Y) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 [] (S 1::S 5::S 1::Y) (by rfl)
  have h6 := stepR base 2 2 true (S 1) (S 6) 3 [S 4] (S 5::S 1::Y) (by rfl)
  have h7 := stepR base 2 1 false (S 5) (S 2) 5 [S 6,S 4] (S 1::Y) (by rfl)
  have h8 := stepL base 1 1 false (S 6) (S 2) 3 [S 4] (S 2::S 1::Y) (by rfl)
  have h9 := stepL base 1 1 true (S 4) (S 5) 5 [] (S 2::S 2::S 1::Y) (by rfl)
  have h10 := sweepR base 1 (S 2) (S 5) 3 2 [S 5] (S 1::Y) (by rfl)
  have h11 := stepR base 1 3 false (S 1) (S 0) 1 [S 5,S 5,S 5] Y (by rfl)
  have h12 := sweepL base 3 (S 5) (S 4) 3 3 [] (S 0::Y) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12

theorem openD (a : Nat) (Y : List Sym) :
    run base (3+3*a) (boundary 3 false [] (U 4 a ++ Y)) =
      some (boundary 0 true (U 3 a ++ [S 2]) Y) := by
  have h0 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 a ++ Y) (by rfl)
  have h1 := sweepR base 0 (S 4) (S 3) 3 a [S 2] Y (by rfl)
  simp only [Szero,left_zero,Bool.false_eq_true,ite_false,ite_true] at h0
  simpa only [U,show 3+a*3=3+3*a by omega] using join h0 h1

theorem eToC (a : Nat) (Y : List Sym) :
    run base (6*a+7) (boundary 4 false (U 3 a ++ [S 2]) Y) =
      some (boundary 2 true (U 6 (a+1) ++ [S 4]) Y) := by
  have h0 := sweepL base 4 (S 3) (S 1) 3 a [S 2] Y (by rfl)
  have h1 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 a ++ Y) (by rfl)
  have h2 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 (a+1) ++ Y) (by rfl)
  have h3 := sweepR base 2 (S 1) (S 6) 3 (a+1) [S 4] Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,Szero,left_zero,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3
  simpa only [U,List.replicate_succ,List.cons_append,show a*3+3+1+(a+1)*3=6*a+7 by omega] using join (join (join h0 h1) h2) h3

theorem bToB (a : Nat) (Y : List Sym) :
    run base (3*a+5) (boundary 1 false (U 6 a ++ [S 4]) Y) =
      some (boundary 1 true [S 5] (U 2 a ++ Y)) := by
  have h0 := sweepL base 1 (S 6) (S 2) 3 a [S 4] Y (by rfl)
  have h1 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 a ++ Y) (by rfl)
  simpa only [U,ite_true,show a*3+5=3*a+5 by omega] using join h0 h1

theorem bToD (a : Nat) (x y : Sym) (Y : List Sym)
    (h : blockExit base 1 true x = some ⟨1,3,false,y⟩) :
    run base (6*a+4) (boundary 1 true [S 5] (U 2 a ++ x::Y)) =
      some (boundary 3 false [] (U 4 (a+1) ++ y::Y)) := by
  have h0 := sweepR base 1 (S 2) (S 5) 3 a [S 5] (x::Y) (by rfl)
  have h1 := stepR base 1 3 false x y 1 (U 5 (a+1)) Y h
  have h2 := sweepL base 3 (S 5) (S 4) 3 (a+1) [] (y::Y) (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,List.append_nil,rep_cons,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2
  simpa only [U,List.replicate_succ,List.cons_append,show a*3+1+(a+1)*3=6*a+4 by omega] using join (join h0 h1) h2

theorem openZero (a : Nat) (x : Sym) (Y : List Sym)
    (h : blockExit base 3 true x = some ⟨1,4,false,x⟩) :
    run base (3*a+8) (boundary 3 false [] (U 4 a ++ S 0::x::Y)) =
      some (boundary 4 true (U 3 (a+1) ++ [S 2]) (x::Y)) := by
  have h0 := openD a (S 0::x::Y)
  have h1 := stepR base 0 3 true (S 0) (S 7) 3 (U 3 a ++ [S 2]) (x::Y) (by rfl)
  have h2 := stepR base 3 4 false x x 1 (S 7::(U 3 a ++ [S 2])) Y h
  have h3 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 a ++ [S 2]) (x::Y) (by rfl)
  have g := join (join (join h0 h1) h2) h3
  simpa only [U,List.replicate_succ,List.cons_append,ite_true,show 3+3*a+3+1+1=3*a+8 by omega] using g

theorem onesPair (a : Nat) (Y : List Sym) :
    run base (18*a+66) (boundary 3 false [] (U 4 a ++ S 0::S 1::S 1::Y)) =
      some (boundary 3 false [] (U 4 (a+4) ++ S 0::Y)) := by
  have h0 := openZero a (S 1) (S 1::Y) (by rfl)
  have h1 := stepR base 4 4 false (S 1) (S 5) 7 (U 3 (a+1) ++ [S 2]) (S 1::Y) (by rfl)
  have h2 := eToC (a+1) (S 5::S 1::Y)
  have h3 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (a+2) ++ [S 4]) (S 1::Y) (by rfl)
  have h4 := bToB (a+2) (S 2::S 1::Y)
  have h5 := bToD (a+3) (S 1) (S 0) Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,ite_true,rep_cons] at h0 h1 h2 h3 h4 h5
  have g := join (join (join (join (join h0 h1) h2) h3) h4) h5
  simpa only [U,List.replicate_succ,List.cons_append,show 3*a+8+7+(6*(a+1)+7)+5+(3*(a+2)+5)+(6*(a+3)+4)=18*a+66 by omega] using g

theorem zeroFive (a : Nat) (Y : List Sym) :
    run base (18*a+82) (boundary 3 false [] (U 4 a ++ S 0::S 5::S 2::S 2::Y)) =
      some (boundary 3 false [] (U 4 (a+5) ++ S 2::Y)) := by
  let X := U 3 (a+1) ++ [S 2]
  have h0 := openZero a (S 5) (S 2::S 2::Y) (by rfl)
  have h1 := stepR base 4 4 true (S 5) (S 1) 7 X (S 2::S 2::Y) (by rfl)
  have h2 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::X) (S 2::Y) (by rfl)
  have h3 := stepL base 1 2 true (S 1) (S 5) 1 X (S 2::S 2::Y) (by rfl)
  have h4 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::X) (S 2::Y) (by rfl)
  have h5 := stepR base 3 1 false (S 2) (S 3) 1 (S 6::S 5::X) Y (by rfl)
  have h6 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::X) (S 3::Y) (by rfl)
  have h7 := stepL base 1 3 false (S 5) (S 2) 3 X (S 2::S 3::Y) (by rfl)
  have h8 := stepL base 3 4 false (S 3) (S 5) 3 (U 3 a ++ [S 2]) (S 2::S 2::S 3::Y) (by rfl)
  have h9 := eToC a (S 5::S 2::S 2::S 3::Y)
  have h10 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (a+1) ++ [S 4]) (S 2::S 2::S 3::Y) (by rfl)
  have h11 := bToB (a+1) (S 2::S 2::S 2::S 3::Y)
  have h12 := bToD (a+4) (S 3) (S 2) Y (by rfl)
  simp only [X,U,List.replicate_succ,List.cons_append,rep_cons,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have g := join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12
  simpa only [U,List.replicate_succ,List.cons_append,show 3*a+8+7+1+1+7+1+3+3+3+(6*a+7)+5+(3*(a+1)+5)+(6*(a+4)+4)=18*a+82 by omega] using g

theorem twosPair (a : Nat) (Y : List Sym) :
    run base (18*a+60) (boundary 3 false [] (U 4 a ++ S 2::S 2::S 2::Y)) =
      some (boundary 3 false [] (U 4 (a+4) ++ S 2::Y)) := by
  have h0 := openD a (S 2::S 2::S 2::Y)
  have h1 := stepR base 0 4 false (S 2) (S 1) 3 (U 3 a ++ [S 2]) (S 2::S 2::Y) (by rfl)
  have h2 := eToC a (S 1::S 2::S 2::Y)
  have h3 := stepR base 2 2 true (S 1) (S 6) 3 (U 6 (a+1) ++ [S 4]) (S 2::S 2::Y) (by rfl)
  have h4 := stepR base 2 3 true (S 2) (S 6) 7 (U 6 (a+2) ++ [S 4]) (S 2::Y) (by rfl)
  have h5 := stepR base 3 1 false (S 2) (S 3) 1 (U 6 (a+3) ++ [S 4]) Y (by rfl)
  have h6 := bToB (a+3) (S 3::Y)
  have h7 := bToD (a+3) (S 3) (S 2) Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,ite_true,rep_cons] at h0 h1 h2 h3 h4 h5 h6 h7
  have g := join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7
  simpa only [U,List.replicate_succ,List.cons_append,show (3+3*a)+3+(6*a+7)+3+7+1+(3*(a+3)+5)+(6*(a+3)+4)=18*a+60 by omega] using g

#print axioms depleted
#print axioms onesPair
#print axioms zeroFive
#print axioms twosPair
end Raw14037B2222Exit
