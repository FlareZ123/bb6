import Raw140OrbitCore
namespace Raw14037G55Scan
open BB6BlockFAR Raw140Orbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- The 55 branch converts the residual three-bank to a five-bank. -/
theorem seed (w a : Nat) (Y : List Sym) :
    run base (12*w+57)
      (boundary 3 false (S 7 :: (U 3 (w+1) ++ [S 2])) (U 4 (a+2) ++ Y)) =
    some (boundary 3 false (S 4 :: U 5 (w+4)) (S 6 :: (U 4 a ++ Y))) := by
  let X := U 3 (w+1) ++ [S 2]
  let R := U 4 a ++ Y
  have h0 := stepL base 3 4 true (S 7) (S 1) 3 X (S 4::S 4::R) (by rfl)
  have h1 := stepR base 4 1 false (S 4) (S 4) 1 (S 1::X) (S 4::R) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 4::S 4::R) (by rfl)
  have h3 := stepR base 2 3 false (S 4) (S 6) 3 (S 5::X) (S 4::R) (by rfl)
  have h4 := stepL base 3 3 false (S 5) (S 4) 3 X (S 6::S 4::R) (by rfl)
  have h5 := stepL base 3 4 false (S 3) (S 5) 3 (U 3 w ++ [S 2]) (S 4::S 6::S 4::R) (by rfl)
  have h6 := sweepL base 4 (S 3) (S 1) 3 w [S 2] (S 5::S 4::S 6::S 4::R) (by rfl)
  have h7 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 w ++ [S 5,S 4,S 6,S 4] ++ R) (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 (w+1) ++ [S 5,S 4,S 6,S 4] ++ R) (by rfl)
  have h9 := sweepR base 2 (S 1) (S 6) 3 (w+1) [S 4] (S 5::S 4::S 6::S 4::R) (by rfl)
  have h10 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (w+1) ++ [S 4]) (S 4::S 6::S 4::R) (by rfl)
  have h11 := sweepL base 1 (S 6) (S 2) 3 (w+1) [S 4] (S 2::S 4::S 6::S 4::R) (by rfl)
  have h12 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (w+2) ++ S 4::S 6::S 4::R) (by rfl)
  have h13 := sweepR base 1 (S 2) (S 5) 3 (w+2) [S 5] (S 4::S 6::S 4::R) (by rfl)
  have h14 := stepR base 1 4 true (S 4) (S 1) 5 (U 5 (w+3)) (S 6::S 4::R) (by rfl)
  have h15 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::U 5 (w+3)) (S 4::R) (by rfl)
  have h16 := stepL base 1 2 true (S 1) (S 5) 1 (U 5 (w+3)) (S 6::S 4::R) (by rfl)
  have h17 := stepR base 2 4 true (S 6) (S 0) 5 (U 5 (w+4)) (S 4::R) (by rfl)
  have h18 := stepR base 4 1 false (S 4) (S 4) 1 (S 0::U 5 (w+4)) R (by rfl)
  have h19 := stepL base 1 2 true (S 0) (S 4) 1 (U 5 (w+4)) (S 4::R) (by rfl)
  have h20 := stepR base 2 3 false (S 4) (S 6) 3 (S 4::U 5 (w+4)) R (by rfl)
  simp only [X,R,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have h := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20)
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,show 3+1+1+3+3+3+w*3+3+1+(w+1)*3+5+(w+1)*3+5+(w+2)*3+5+1+1+5+1+1+3=12*w+57 by omega] using h

theorem four (X Y : List Sym) :
    run base 19 (boundary 3 false (S 4::X) (S 6::(S 4::Y))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 6::Y)) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 4::Y)) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 4::Y) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 4::Y)) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 4::Y) (by rfl)
  have h4 := stepR base 4 1 false (S 4) (S 4) 1 (S 0::(S 5::X)) Y (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 4::Y) (by rfl)
  have h6 := stepR base 2 3 false (S 4) (S 6) 3 (S 4::(S 5::X)) Y (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6
  exact (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6)

theorem twoSix (X Y : List Sym) :
    run base 26 (boundary 3 false (S 4::X) (S 6::(S 6::(S 4::Y)))) =
      some (boundary 3 false (S 4::(S 4::(S 5::X))) (S 6::Y)) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 4::Y))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 4::Y)) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 4::Y))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 4::Y)) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 4::Y) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 4::Y)) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 4::Y) (by rfl)
  have h7 := stepR base 4 1 false (S 4) (S 4) 1 (S 0::(S 4::(S 5::X))) Y (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 4::Y) (by rfl)
  have h9 := stepR base 2 3 false (S 4) (S 6) 3 (S 4::(S 4::(S 5::X))) Y (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)

theorem fours (n : Nat) (X Y : List Sym) :
    run base (19*n) (boundary 3 false (S 4::X) (S 6::(U 4 n ++ Y))) =
      some (boundary 3 false (S 4::(U 5 n ++ X)) (S 6::Y)) := by
  induction n generalizing X with
  | zero => simp [run]
  | succ n ih =>
    have h := join (four X (U 4 n ++ Y)) (ih (S 5::X))
    simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons,show 19+19*n=19*(n+1) by omega] using h

theorem triple (X Y : List Sym) :
    run base 45 (boundary 3 false (S 4::X) (S 6::S 6::S 4::S 4::Y)) =
      some (boundary 3 false (S 4::S 5::S 4::S 5::X) (S 6::Y)) :=
  join (twoSix X (S 4::Y)) (four (S 4::S 5::X) Y)

def bword : Nat → List Sym
  | 0 => []
  | n+1 => S 6::S 4::S 4::bword n

def revword : Nat → List Sym
  | 0 => []
  | n+1 => S 5::S 4::S 5::revword n

theorem revword_snoc (n : Nat) : revword (n+1) = revword n ++ [S 5,S 4,S 5] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [revword,List.cons_append]
    rw [←ih]; rfl

theorem triples (n : Nat) (X Y : List Sym) :
    run base (45*n) (boundary 3 false (S 4::X) (S 6::(bword n ++ Y))) =
      some (boundary 3 false (S 4::(revword n ++ X)) (S 6::Y)) := by
  induction n generalizing X with
  | zero => simp [bword,revword,run]
  | succ n ih =>
    have h := join (triple X (bword n ++ Y)) (ih (S 5::S 4::S 5::X))
    simpa only [bword,List.cons_append,revword_snoc,List.append_assoc,List.nil_append,show 45+45*n=45*(n+1) by omega] using h

theorem flip62 (X : List Sym) :
    run base 49 (boundary 3 false (S 4::X) (S 6::(S 6::(S 2::[])))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 4::(S 4::[]))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 2::[]))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 2::[])) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 2::[]))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 2::[])) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 2::[]) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 2::[])) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 2::[]) (by rfl)
  have h7 := stepR base 4 1 false (S 2) (S 2) 1 (S 0::(S 4::(S 5::X))) [] (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 2::[]) (by rfl)
  have h9 := stepR base 2 3 true (S 2) (S 6) 7 (S 4::(S 4::(S 5::X))) [] (by rfl)
  have h10 := stepR base 3 1 false (S 0) (S 1) 1 (S 6::(S 4::(S 4::(S 5::X)))) [] (by rfl)
  have h11 := stepL base 1 1 false (S 6) (S 2) 3 (S 4::(S 4::(S 5::X))) (S 1::[]) (by rfl)
  have h12 := stepL base 1 1 true (S 4) (S 5) 5 (S 4::(S 5::X)) (S 2::(S 1::[])) (by rfl)
  have h13 := stepR base 1 1 true (S 2) (S 5) 3 (S 5::(S 4::(S 5::X))) (S 1::[]) (by rfl)
  have h14 := stepR base 1 3 false (S 1) (S 0) 1 (S 5::(S 5::(S 4::(S 5::X)))) [] (by rfl)
  have h15 := stepL base 3 3 false (S 5) (S 4) 3 (S 5::(S 4::(S 5::X))) [] (by rfl)
  have h16 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::(S 5::X)) (S 4::[]) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16)

theorem flip64 (X : List Sym) :
    run base 71 (boundary 3 false (S 4::X) (S 6::(S 6::(S 4::[])))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 4::(S 2::(S 2::(S 1::[]))))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 4::[]))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 4::[])) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 4::[]))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 4::[])) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 4::[]) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 4::[])) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 4::[]) (by rfl)
  have h7 := stepR base 4 1 false (S 4) (S 4) 1 (S 0::(S 4::(S 5::X))) [] (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 4::[]) (by rfl)
  have h9 := stepR base 2 3 false (S 4) (S 6) 3 (S 4::(S 4::(S 5::X))) [] (by rfl)
  have h10 := stepL base 3 4 true (S 4) (S 1) 7 (S 4::(S 5::X)) (S 6::[]) (by rfl)
  have h11 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::(S 4::(S 5::X))) [] (by rfl)
  have h12 := stepL base 1 2 true (S 1) (S 5) 1 (S 4::(S 5::X)) (S 6::[]) (by rfl)
  have h13 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::(S 4::(S 5::X))) [] (by rfl)
  have h14 := stepR base 4 1 false (S 0) (S 0) 1 (S 0::(S 5::(S 4::(S 5::X)))) [] (by rfl)
  have h15 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::(S 4::(S 5::X))) [] (by rfl)
  have h16 := stepR base 2 3 false (S 0) (S 2) 3 (S 4::(S 5::(S 4::(S 5::X)))) [] (by rfl)
  have h17 := stepL base 3 4 true (S 4) (S 1) 7 (S 5::(S 4::(S 5::X))) (S 2::[]) (by rfl)
  have h18 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::(S 5::(S 4::(S 5::X)))) [] (by rfl)
  have h19 := stepL base 1 2 true (S 1) (S 5) 1 (S 5::(S 4::(S 5::X))) (S 2::[]) (by rfl)
  have h20 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::(S 5::(S 4::(S 5::X)))) [] (by rfl)
  have h21 := stepR base 3 1 false (S 0) (S 1) 1 (S 6::(S 5::(S 5::(S 4::(S 5::X))))) [] (by rfl)
  have h22 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::(S 5::(S 4::(S 5::X)))) (S 1::[]) (by rfl)
  have h23 := stepL base 1 3 false (S 5) (S 2) 3 (S 5::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h24 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::(S 5::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24)

theorem flip6221 (X : List Sym) :
    run base 49 (boundary 3 false (S 4::X) (S 6::(S 6::(S 2::(S 2::(S 1::[])))))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 4::(S 4::(S 2::(S 1::[]))))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 2::(S 2::(S 1::[]))))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 2::(S 2::(S 1::[])))) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 2::(S 2::(S 1::[]))))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 2::(S 2::(S 1::[])))) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 2::(S 2::(S 1::[])))) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h7 := stepR base 4 1 false (S 2) (S 2) 1 (S 0::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h9 := stepR base 2 3 true (S 2) (S 6) 7 (S 4::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h10 := stepR base 3 1 false (S 2) (S 3) 1 (S 6::(S 4::(S 4::(S 5::X)))) (S 1::[]) (by rfl)
  have h11 := stepL base 1 1 false (S 6) (S 2) 3 (S 4::(S 4::(S 5::X))) (S 3::(S 1::[])) (by rfl)
  have h12 := stepL base 1 1 true (S 4) (S 5) 5 (S 4::(S 5::X)) (S 2::(S 3::(S 1::[]))) (by rfl)
  have h13 := stepR base 1 1 true (S 2) (S 5) 3 (S 5::(S 4::(S 5::X))) (S 3::(S 1::[])) (by rfl)
  have h14 := stepR base 1 3 false (S 3) (S 2) 1 (S 5::(S 5::(S 4::(S 5::X)))) (S 1::[]) (by rfl)
  have h15 := stepL base 3 3 false (S 5) (S 4) 3 (S 5::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h16 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::(S 5::X)) (S 4::(S 2::(S 1::[]))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16)

theorem flip6421 (X : List Sym) :
    run base 73 (boundary 3 false (S 4::X) (S 6::(S 6::(S 4::(S 2::(S 1::[])))))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 4::(S 4::(S 0::(S 5::[]))))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 4::(S 2::(S 1::[]))))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 4::(S 2::(S 1::[])))) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 4::(S 2::(S 1::[]))))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 4::(S 2::(S 1::[])))) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 4::(S 2::(S 1::[]))) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 4::(S 2::(S 1::[])))) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 4::(S 2::(S 1::[]))) (by rfl)
  have h7 := stepR base 4 1 false (S 4) (S 4) 1 (S 0::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 4::(S 2::(S 1::[]))) (by rfl)
  have h9 := stepR base 2 3 false (S 4) (S 6) 3 (S 4::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h10 := stepL base 3 4 true (S 4) (S 1) 7 (S 4::(S 5::X)) (S 6::(S 2::(S 1::[]))) (by rfl)
  have h11 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h12 := stepL base 1 2 true (S 1) (S 5) 1 (S 4::(S 5::X)) (S 6::(S 2::(S 1::[]))) (by rfl)
  have h13 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h14 := stepR base 4 1 false (S 2) (S 2) 1 (S 0::(S 5::(S 4::(S 5::X)))) (S 1::[]) (by rfl)
  have h15 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::(S 4::(S 5::X))) (S 2::(S 1::[])) (by rfl)
  have h16 := stepR base 2 3 true (S 2) (S 6) 7 (S 4::(S 5::(S 4::(S 5::X)))) (S 1::[]) (by rfl)
  have h17 := stepR base 3 4 false (S 1) (S 1) 1 (S 6::(S 4::(S 5::(S 4::(S 5::X))))) [] (by rfl)
  have h18 := stepL base 4 4 true (S 6) (S 2) 1 (S 4::(S 5::(S 4::(S 5::X)))) (S 1::[]) (by rfl)
  have h19 := stepR base 4 4 false (S 1) (S 5) 7 (S 2::(S 4::(S 5::(S 4::(S 5::X))))) [] (by rfl)
  have h20 := stepL base 4 1 false (S 2) (S 1) 3 (S 4::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h21 := stepL base 1 1 true (S 4) (S 5) 5 (S 5::(S 4::(S 5::X))) (S 1::(S 5::[])) (by rfl)
  have h22 := stepR base 1 3 false (S 1) (S 0) 1 (S 5::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h23 := stepL base 3 3 false (S 5) (S 4) 3 (S 5::(S 4::(S 5::X))) (S 0::(S 5::[])) (by rfl)
  have h24 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::(S 5::X)) (S 4::(S 0::(S 5::[]))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24)

theorem flip6405 (X : List Sym) :
    run base 87 (boundary 3 false (S 4::X) (S 6::(S 6::(S 4::(S 0::(S 5::[])))))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 4::(S 2::(S 5::(S 4::(S 2::[])))))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 4::(S 0::(S 5::[]))))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 4::(S 0::(S 5::[])))) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 4::(S 0::(S 5::[]))))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 4::(S 0::(S 5::[])))) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 4::(S 0::(S 5::[]))) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 4::(S 0::(S 5::[])))) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 4::(S 0::(S 5::[]))) (by rfl)
  have h7 := stepR base 4 1 false (S 4) (S 4) 1 (S 0::(S 4::(S 5::X))) (S 0::(S 5::[])) (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 4::(S 0::(S 5::[]))) (by rfl)
  have h9 := stepR base 2 3 false (S 4) (S 6) 3 (S 4::(S 4::(S 5::X))) (S 0::(S 5::[])) (by rfl)
  have h10 := stepL base 3 4 true (S 4) (S 1) 7 (S 4::(S 5::X)) (S 6::(S 0::(S 5::[]))) (by rfl)
  have h11 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::(S 4::(S 5::X))) (S 0::(S 5::[])) (by rfl)
  have h12 := stepL base 1 2 true (S 1) (S 5) 1 (S 4::(S 5::X)) (S 6::(S 0::(S 5::[]))) (by rfl)
  have h13 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::(S 4::(S 5::X))) (S 0::(S 5::[])) (by rfl)
  have h14 := stepR base 4 1 false (S 0) (S 0) 1 (S 0::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h15 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::(S 4::(S 5::X))) (S 0::(S 5::[])) (by rfl)
  have h16 := stepR base 2 3 false (S 0) (S 2) 3 (S 4::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h17 := stepL base 3 4 true (S 4) (S 1) 7 (S 5::(S 4::(S 5::X))) (S 2::(S 5::[])) (by rfl)
  have h18 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h19 := stepL base 1 2 true (S 1) (S 5) 1 (S 5::(S 4::(S 5::X))) (S 2::(S 5::[])) (by rfl)
  have h20 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h21 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::(S 5::(S 5::(S 4::(S 5::X))))) [] (by rfl)
  have h22 := stepL base 4 4 true (S 6) (S 2) 1 (S 5::(S 5::(S 4::(S 5::X)))) (S 5::[]) (by rfl)
  have h23 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::(S 5::(S 5::(S 4::(S 5::X))))) [] (by rfl)
  have h24 := stepR base 4 1 false (S 0) (S 0) 1 (S 1::(S 2::(S 5::(S 5::(S 4::(S 5::X)))))) [] (by rfl)
  have h25 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::(S 5::(S 5::(S 4::(S 5::X))))) [] (by rfl)
  have h26 := stepR base 2 3 false (S 0) (S 2) 3 (S 5::(S 2::(S 5::(S 5::(S 4::(S 5::X)))))) [] (by rfl)
  have h27 := stepL base 3 3 false (S 5) (S 4) 3 (S 2::(S 5::(S 5::(S 4::(S 5::X))))) (S 2::[]) (by rfl)
  have h28 := stepL base 3 1 false (S 2) (S 5) 3 (S 5::(S 5::(S 4::(S 5::X)))) (S 4::(S 2::[])) (by rfl)
  have h29 := stepL base 1 3 false (S 5) (S 2) 3 (S 5::(S 4::(S 5::X))) (S 5::(S 4::(S 2::[]))) (by rfl)
  have h30 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::(S 5::X)) (S 2::(S 5::(S 4::(S 2::[])))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26) h27) h28) h29) h30)

theorem flip62542 (X : List Sym) :
    run base 59 (boundary 3 false (S 4::X) (S 6::(S 6::(S 2::(S 5::(S 4::(S 2::[]))))))) =
      some (boundary 3 false (S 4::(S 5::X)) (S 4::(S 4::(S 4::(S 6::(S 2::[])))))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 X (S 6::(S 6::(S 2::(S 5::(S 4::(S 2::[])))))) (by rfl)
  have h1 := stepR base 4 1 false (S 6) (S 6) 1 (S 1::X) (S 6::(S 2::(S 5::(S 4::(S 2::[]))))) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 X (S 6::(S 6::(S 2::(S 5::(S 4::(S 2::[])))))) (by rfl)
  have h3 := stepR base 2 4 true (S 6) (S 0) 5 (S 5::X) (S 6::(S 2::(S 5::(S 4::(S 2::[]))))) (by rfl)
  have h4 := stepR base 4 1 false (S 6) (S 6) 1 (S 0::(S 5::X)) (S 2::(S 5::(S 4::(S 2::[])))) (by rfl)
  have h5 := stepL base 1 2 true (S 0) (S 4) 1 (S 5::X) (S 6::(S 2::(S 5::(S 4::(S 2::[]))))) (by rfl)
  have h6 := stepR base 2 4 true (S 6) (S 0) 5 (S 4::(S 5::X)) (S 2::(S 5::(S 4::(S 2::[])))) (by rfl)
  have h7 := stepR base 4 1 false (S 2) (S 2) 1 (S 0::(S 4::(S 5::X))) (S 5::(S 4::(S 2::[]))) (by rfl)
  have h8 := stepL base 1 2 true (S 0) (S 4) 1 (S 4::(S 5::X)) (S 2::(S 5::(S 4::(S 2::[])))) (by rfl)
  have h9 := stepR base 2 3 true (S 2) (S 6) 7 (S 4::(S 4::(S 5::X))) (S 5::(S 4::(S 2::[]))) (by rfl)
  have h10 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::(S 4::(S 4::(S 5::X)))) (S 4::(S 2::[])) (by rfl)
  have h11 := stepL base 4 4 true (S 6) (S 2) 1 (S 4::(S 4::(S 5::X))) (S 5::(S 4::(S 2::[]))) (by rfl)
  have h12 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::(S 4::(S 4::(S 5::X)))) (S 4::(S 2::[])) (by rfl)
  have h13 := stepR base 4 1 false (S 4) (S 4) 1 (S 1::(S 2::(S 4::(S 4::(S 5::X))))) (S 2::[]) (by rfl)
  have h14 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::(S 4::(S 4::(S 5::X)))) (S 4::(S 2::[])) (by rfl)
  have h15 := stepR base 2 3 false (S 4) (S 6) 3 (S 5::(S 2::(S 4::(S 4::(S 5::X))))) (S 2::[]) (by rfl)
  have h16 := stepL base 3 3 false (S 5) (S 4) 3 (S 2::(S 4::(S 4::(S 5::X)))) (S 6::(S 2::[])) (by rfl)
  have h17 := stepL base 3 1 false (S 2) (S 5) 3 (S 4::(S 4::(S 5::X))) (S 4::(S 6::(S 2::[]))) (by rfl)
  have h18 := stepL base 1 1 true (S 4) (S 5) 5 (S 4::(S 5::X)) (S 5::(S 4::(S 6::(S 2::[])))) (by rfl)
  have h19 := stepR base 1 3 false (S 5) (S 4) 1 (S 5::(S 4::(S 5::X))) (S 4::(S 6::(S 2::[]))) (by rfl)
  have h20 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::(S 5::X)) (S 4::(S 4::(S 6::(S 2::[])))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20)

theorem backOne (X Y : List Sym) :
    run base 21 (boundary 3 false (S 4::(S 5::(S 5::(S 4::X)))) (S 4::Y)) =
      some (boundary 3 false (S 4::X) (S 4::(S 4::(S 4::(S 6::Y))))) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 (S 5::(S 5::(S 4::X))) (S 4::Y) (by rfl)
  have h1 := stepR base 4 1 false (S 4) (S 4) 1 (S 1::(S 5::(S 5::(S 4::X)))) Y (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 (S 5::(S 5::(S 4::X))) (S 4::Y) (by rfl)
  have h3 := stepR base 2 3 false (S 4) (S 6) 3 (S 5::(S 5::(S 5::(S 4::X)))) Y (by rfl)
  have h4 := stepL base 3 3 false (S 5) (S 4) 3 (S 5::(S 5::(S 4::X))) (S 6::Y) (by rfl)
  have h5 := stepL base 3 3 false (S 5) (S 4) 3 (S 5::(S 4::X)) (S 4::(S 6::Y)) (by rfl)
  have h6 := stepL base 3 3 false (S 5) (S 4) 3 (S 4::X) (S 4::(S 4::(S 6::Y))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6
  exact (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6)

def backword : Nat → List Sym
  | 0 => []
  | n+1 => S 5::S 5::S 4::backword n

theorem rev_to_back (n : Nat) (X : List Sym) :
    S 5::(revword n ++ X) = backword n ++ S 5::X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [revword,backword,List.cons_append]
    rw [ih]

theorem bword_snoc (n : Nat) : bword (n+1) = bword n ++ [S 6,S 4,S 4] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bword,List.cons_append]
    rw [←ih]
    rfl

theorem backMany (n : Nat) (X Y : List Sym) :
    run base (21*n) (boundary 3 false (S 4::(backword n ++ X)) (S 4::S 4::S 4::Y)) =
      some (boundary 3 false (S 4::X) (S 4::S 4::S 4::(bword n ++ Y))) := by
  induction n generalizing Y with
  | zero => simp [backword,bword,run]
  | succ n ih =>
    have h := join (backOne (backword n ++ X) (S 4::S 4::Y)) (ih (S 6::S 4::S 4::Y))
    simpa only [backword,List.cons_append,bword_snoc,List.append_assoc,List.nil_append,show 21+21*n=21*(n+1) by omega] using h

theorem backEnd (k : Nat) (Y : List Sym) :
    run base (3*k+18) (boundary 3 false (S 4::U 5 (k+1)) (S 4::S 4::S 4::Y)) =
      some (boundary 3 false [] (U 4 (k+2) ++ S 6::S 4::S 4::Y)) := by
  have h0 := stepL base 3 4 true (S 4) (S 1) 7 (U 5 (k+1)) (S 4::S 4::S 4::Y) (by rfl)
  have h1 := stepR base 4 1 false (S 4) (S 4) 1 (S 1::U 5 (k+1)) (S 4::S 4::Y) (by rfl)
  have h2 := stepL base 1 2 true (S 1) (S 5) 1 (U 5 (k+1)) (S 4::S 4::S 4::Y) (by rfl)
  have h3 := stepR base 2 3 false (S 4) (S 6) 3 (U 5 (k+2)) (S 4::S 4::Y) (by rfl)
  have h4 := sweepL base 3 (S 5) (S 4) 3 (k+2) [] (S 6::S 4::S 4::Y) (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at h0 h1 h2 h3 h4
  have h := join (join (join (join h0 h1) h2) h3) h4
  simpa only [U,List.replicate_succ,List.cons_append,show 7+1+1+3+(k+2)*3=3*k+18 by omega] using h

theorem backward (n k r : Nat) (Y : List Sym) :
    run base (21*(n+1)+3*k+18)
      (boundary 3 false (S 4::S 5::(revword (n+1) ++ U 5 k)) (S 4::(U 4 r ++ Y))) =
    some (boundary 3 false [] (U 4 (k+2) ++ bword (n+1) ++ S 6::(U 4 r ++ Y))) := by
  rw [rev_to_back]
  have h0 := backOne (backword n ++ S 5::U 5 k) (U 4 r ++ Y)
  have h1 := backMany n (S 5::U 5 k) (S 6::(U 4 r ++ Y))
  have h2 := backEnd k (bword n ++ S 6::(U 4 r ++ Y))
  have h := join (join h0 h1) h2
  simpa only [backword,bword,U,List.replicate_succ,List.cons_append,List.append_assoc,show 21+21*n+(3*k+18)=21*(n+1)+3*k+18 by omega] using h

#print axioms seed
#print axioms four
#print axioms fours
#print axioms twoSix
#print axioms triples
#print axioms flip62
#print axioms flip64
#print axioms flip6221
#print axioms flip6421
#print axioms flip6405
#print axioms flip62542
#print axioms backward
end Raw14037G55Scan
