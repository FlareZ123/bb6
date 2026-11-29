import Raw140OrbitCore
namespace Raw14037B2222Seed
open BB6BlockFAR Raw140Orbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

theorem empty (X : List Sym) :
    run base 32 (boundary 4 true (S 2::X) (S 3::[])) =
      some (boundary 1 false X (S 2::(S 1::(S 5::[])))) := by
  have h0 := stepR base 4 3 true (S 3) (S 6) 5 (S 2::X) [] (by rfl)
  have h1 := stepR base 3 1 false (S 0) (S 1) 1 (S 6::(S 2::X)) [] (by rfl)
  have h2 := stepL base 1 1 false (S 6) (S 2) 3 (S 2::X) (S 1::[]) (by rfl)
  have h3 := stepL base 1 2 true (S 2) (S 6) 1 X (S 2::(S 1::[])) (by rfl)
  have h4 := stepR base 2 3 true (S 2) (S 6) 7 (S 6::X) (S 1::[]) (by rfl)
  have h5 := stepR base 3 4 false (S 1) (S 1) 1 (S 6::(S 6::X)) [] (by rfl)
  have h6 := stepL base 4 4 true (S 6) (S 2) 1 (S 6::X) (S 1::[]) (by rfl)
  have h7 := stepR base 4 4 false (S 1) (S 5) 7 (S 2::(S 6::X)) [] (by rfl)
  have h8 := stepL base 4 1 false (S 2) (S 1) 3 (S 6::X) (S 5::[]) (by rfl)
  have h9 := stepL base 1 1 false (S 6) (S 2) 3 X (S 1::(S 5::[])) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)
#print axioms empty

theorem t15 (X : List Sym) :
    run base 32 (boundary 4 true (S 2::X) (S 3::(S 1::(S 5::[])))) =
      some (boundary 1 false X (S 2::(S 2::(S 2::(S 5::[]))))) := by
  have h0 := stepR base 4 3 true (S 3) (S 6) 5 (S 2::X) (S 1::(S 5::[])) (by rfl)
  have h1 := stepR base 3 4 false (S 1) (S 1) 1 (S 6::(S 2::X)) (S 5::[]) (by rfl)
  have h2 := stepL base 4 4 true (S 6) (S 2) 1 (S 2::X) (S 1::(S 5::[])) (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 (S 2::(S 2::X)) (S 5::[]) (by rfl)
  have h4 := stepL base 4 1 false (S 2) (S 1) 3 (S 2::X) (S 5::(S 5::[])) (by rfl)
  have h5 := stepL base 1 2 true (S 2) (S 6) 1 X (S 1::(S 5::(S 5::[]))) (by rfl)
  have h6 := stepR base 2 2 true (S 1) (S 6) 3 (S 6::X) (S 5::(S 5::[])) (by rfl)
  have h7 := stepR base 2 1 false (S 5) (S 2) 5 (S 6::(S 6::X)) (S 5::[]) (by rfl)
  have h8 := stepL base 1 1 false (S 6) (S 2) 3 (S 6::X) (S 2::(S 5::[])) (by rfl)
  have h9 := stepL base 1 1 false (S 6) (S 2) 3 X (S 2::(S 2::(S 5::[]))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)
#print axioms t15

theorem t5 (X : List Sym) :
    run base 34 (boundary 4 true (S 2::X) (S 3::(S 5::[]))) =
      some (boundary 1 false X (S 2::(S 2::(S 4::(S 2::[]))))) := by
  have h0 := stepR base 4 3 true (S 3) (S 6) 5 (S 2::X) (S 5::[]) (by rfl)
  have h1 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::(S 2::X)) [] (by rfl)
  have h2 := stepL base 4 4 true (S 6) (S 2) 1 (S 2::X) (S 5::[]) (by rfl)
  have h3 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::(S 2::X)) [] (by rfl)
  have h4 := stepR base 4 1 false (S 0) (S 0) 1 (S 1::(S 2::(S 2::X))) [] (by rfl)
  have h5 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::(S 2::X)) [] (by rfl)
  have h6 := stepR base 2 3 false (S 0) (S 2) 3 (S 5::(S 2::(S 2::X))) [] (by rfl)
  have h7 := stepL base 3 3 false (S 5) (S 4) 3 (S 2::(S 2::X)) (S 2::[]) (by rfl)
  have h8 := stepL base 3 1 false (S 2) (S 5) 3 (S 2::X) (S 4::(S 2::[])) (by rfl)
  have h9 := stepL base 1 2 true (S 2) (S 6) 1 X (S 5::(S 4::(S 2::[]))) (by rfl)
  have h10 := stepR base 2 1 false (S 5) (S 2) 5 (S 6::X) (S 4::(S 2::[])) (by rfl)
  have h11 := stepL base 1 1 false (S 6) (S 2) 3 X (S 2::(S 4::(S 2::[]))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11)
#print axioms t5

theorem t42 (X : List Sym) :
    run base 48 (boundary 4 true (S 2::X) (S 3::(S 4::(S 2::[])))) =
      some (boundary 1 false X (S 2::(S 5::(S 2::(S 2::(S 1::[])))))) := by
  have h0 := stepR base 4 3 true (S 3) (S 6) 5 (S 2::X) (S 4::(S 2::[])) (by rfl)
  have h1 := stepR base 3 1 false (S 4) (S 5) 1 (S 6::(S 2::X)) (S 2::[]) (by rfl)
  have h2 := stepL base 1 1 false (S 6) (S 2) 3 (S 2::X) (S 5::(S 2::[])) (by rfl)
  have h3 := stepL base 1 2 true (S 2) (S 6) 1 X (S 2::(S 5::(S 2::[]))) (by rfl)
  have h4 := stepR base 2 3 true (S 2) (S 6) 7 (S 6::X) (S 5::(S 2::[])) (by rfl)
  have h5 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::(S 6::X)) (S 2::[]) (by rfl)
  have h6 := stepL base 4 4 true (S 6) (S 2) 1 (S 6::X) (S 5::(S 2::[])) (by rfl)
  have h7 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::(S 6::X)) (S 2::[]) (by rfl)
  have h8 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::(S 2::(S 6::X))) [] (by rfl)
  have h9 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::(S 6::X)) (S 2::[]) (by rfl)
  have h10 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::(S 2::(S 6::X))) [] (by rfl)
  have h11 := stepR base 3 1 false (S 0) (S 1) 1 (S 6::(S 5::(S 2::(S 6::X)))) [] (by rfl)
  have h12 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::(S 2::(S 6::X))) (S 1::[]) (by rfl)
  have h13 := stepL base 1 3 false (S 5) (S 2) 3 (S 2::(S 6::X)) (S 2::(S 1::[])) (by rfl)
  have h14 := stepL base 3 1 false (S 2) (S 5) 3 (S 6::X) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h15 := stepL base 1 1 false (S 6) (S 2) 3 X (S 5::(S 2::(S 2::(S 1::[])))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15)
#print axioms t42

theorem t5221 (X : List Sym) :
    run base 42 (boundary 4 true (S 2::X) (S 3::(S 5::(S 2::(S 2::(S 1::[])))))) =
      some (boundary 1 false X (S 2::(S 2::(S 2::(S 2::(S 3::(S 1::[]))))))) := by
  have h0 := stepR base 4 3 true (S 3) (S 6) 5 (S 2::X) (S 5::(S 2::(S 2::(S 1::[])))) (by rfl)
  have h1 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::(S 2::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h2 := stepL base 4 4 true (S 6) (S 2) 1 (S 2::X) (S 5::(S 2::(S 2::(S 1::[])))) (by rfl)
  have h3 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::(S 2::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h4 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::(S 2::(S 2::X))) (S 2::(S 1::[])) (by rfl)
  have h5 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::(S 2::X)) (S 2::(S 2::(S 1::[]))) (by rfl)
  have h6 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::(S 2::(S 2::X))) (S 2::(S 1::[])) (by rfl)
  have h7 := stepR base 3 1 false (S 2) (S 3) 1 (S 6::(S 5::(S 2::(S 2::X)))) (S 1::[]) (by rfl)
  have h8 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::(S 2::(S 2::X))) (S 3::(S 1::[])) (by rfl)
  have h9 := stepL base 1 3 false (S 5) (S 2) 3 (S 2::(S 2::X)) (S 2::(S 3::(S 1::[]))) (by rfl)
  have h10 := stepL base 3 1 false (S 2) (S 5) 3 (S 2::X) (S 2::(S 2::(S 3::(S 1::[])))) (by rfl)
  have h11 := stepL base 1 2 true (S 2) (S 6) 1 X (S 5::(S 2::(S 2::(S 3::(S 1::[]))))) (by rfl)
  have h12 := stepR base 2 1 false (S 5) (S 2) 5 (S 6::X) (S 2::(S 2::(S 3::(S 1::[])))) (by rfl)
  have h13 := stepL base 1 1 false (S 6) (S 2) 3 X (S 2::(S 2::(S 2::(S 3::(S 1::[]))))) (by rfl)
  simp only [Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,right_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13)
#print axioms t5221
end Raw14037B2222Seed
