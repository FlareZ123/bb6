import Raw14037SixBank
namespace Raw14037ATailAffine
open BB6BlockFAR Raw140Orbit
attribute [local irreducible] boundary run
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem five11Prefix (X : List Sym) :
    run base 76 (boundary 3 true (S 6::S 2::X) [S 5,S 1,S 1]) =
      some (boundary 1 false (S 6::S 6::S 6::X) [S 2,S 4,S 2]) := by
  have h0 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::S 2::X) [S 1,S 1] (by rfl)
  have h1 := stepL base 4 4 true (S 6) (S 2) 1 (S 2::X) [S 5,S 1,S 1] (by rfl)
  have h2 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::S 2::X) [S 1,S 1] (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 (S 1::S 2::S 2::X) [S 1] (by rfl)
  have h4 := stepL base 4 3 true (S 1) (S 7) 3 (S 2::S 2::X) [S 5,S 1] (by rfl)
  have h5 := stepR base 3 4 false (S 5) (S 5) 1 (S 7::S 2::S 2::X) [S 1] (by rfl)
  have h6 := stepL base 4 4 true (S 7) (S 3) 1 (S 2::S 2::X) [S 5,S 1] (by rfl)
  have h7 := stepR base 4 4 true (S 5) (S 1) 7 (S 3::S 2::S 2::X) [S 1] (by rfl)
  have h8 := stepR base 4 4 false (S 1) (S 5) 7 (S 1::S 3::S 2::S 2::X) [] (by rfl)
  have h9 := stepL base 4 3 true (S 1) (S 7) 3 (S 3::S 2::S 2::X) [S 5] (by rfl)
  have h10 := stepR base 3 4 false (S 5) (S 5) 1 (S 7::S 3::S 2::S 2::X) [] (by rfl)
  have h11 := stepL base 4 4 true (S 7) (S 3) 1 (S 3::S 2::S 2::X) [S 5] (by rfl)
  have h12 := stepR base 4 4 true (S 5) (S 1) 7 (S 3::S 3::S 2::S 2::X) [] (by rfl)
  have h13 := stepR base 4 1 false (S 0) (S 0) 1 (S 1::S 3::S 3::S 2::S 2::X) [] (by rfl)
  have h14 := stepL base 1 2 true (S 1) (S 5) 1 (S 3::S 3::S 2::S 2::X) [] (by rfl)
  have h15 := stepR base 2 3 false (S 0) (S 2) 3 (S 5::S 3::S 3::S 2::S 2::X) [] (by rfl)
  have h16 := stepL base 3 3 false (S 5) (S 4) 3 (S 3::S 3::S 2::S 2::X) [S 2] (by rfl)
  have h17 := stepL base 3 4 false (S 3) (S 5) 3 (S 3::S 2::S 2::X) [S 4,S 2] (by rfl)
  have h18 := stepL base 4 4 false (S 3) (S 1) 3 (S 2::S 2::X) [S 5,S 4,S 2] (by rfl)
  have h19 := stepL base 4 1 false (S 2) (S 1) 3 (S 2::X) [S 1,S 5,S 4,S 2] (by rfl)
  have h20 := stepL base 1 2 true (S 2) (S 6) 1 X [S 1,S 1,S 5,S 4,S 2] (by rfl)
  have h21 := stepR base 2 2 true (S 1) (S 6) 3 (S 6::X) [S 1,S 5,S 4,S 2] (by rfl)
  have h22 := stepR base 2 2 true (S 1) (S 6) 3 (S 6::S 6::X) [S 5,S 4,S 2] (by rfl)
  have h23 := stepR base 2 1 false (S 5) (S 2) 5 (S 6::S 6::S 6::X) [S 4,S 2] (by rfl)
  simp only [Szero,left_zero,right_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  exact join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23

theorem four2Prefix (X : List Sym) :
    run base 40 (boundary 3 true (S 6::S 2::X) [S 4,S 2]) =
      some (boundary 1 false (S 6::X) [S 5,S 2,S 2,S 1]) := by
  have h0 := stepR base 3 1 false (S 4) (S 5) 1 (S 6::S 2::X) [S 2] (by rfl)
  have h1 := stepL base 1 1 false (S 6) (S 2) 3 (S 2::X) [S 5,S 2] (by rfl)
  have h2 := stepL base 1 2 true (S 2) (S 6) 1 X [S 2,S 5,S 2] (by rfl)
  have h3 := stepR base 2 3 true (S 2) (S 6) 7 (S 6::X) [S 5,S 2] (by rfl)
  have h4 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::S 6::X) [S 2] (by rfl)
  have h5 := stepL base 4 4 true (S 6) (S 2) 1 (S 6::X) [S 5,S 2] (by rfl)
  have h6 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::S 6::X) [S 2] (by rfl)
  have h7 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::S 2::S 6::X) [] (by rfl)
  have h8 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::S 6::X) [S 2] (by rfl)
  have h9 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::S 2::S 6::X) [] (by rfl)
  have h10 := stepR base 3 1 false (S 0) (S 1) 1 (S 6::S 5::S 2::S 6::X) [] (by rfl)
  have h11 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::S 2::S 6::X) [S 1] (by rfl)
  have h12 := stepL base 1 3 false (S 5) (S 2) 3 (S 2::S 6::X) [S 2,S 1] (by rfl)
  have h13 := stepL base 3 1 false (S 2) (S 5) 3 (S 6::X) [S 2,S 2,S 1] (by rfl)
  simp only [Szero,left_zero,right_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact join (join (join (join (join (join (join (join (join (join (join (join (join (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13

theorem five221Prefix (X : List Sym) :
    run base 34 (boundary 3 true (S 6::S 2::X) [S 5,S 2,S 2,S 1]) =
      some (boundary 1 false (S 6::X) [S 2,S 2,S 2,S 3,S 1]) := by
  have h0 := stepR base 3 4 false (S 5) (S 5) 1 (S 6::S 2::X) [S 2,S 2,S 1] (by rfl)
  have h1 := stepL base 4 4 true (S 6) (S 2) 1 (S 2::X) [S 5,S 2,S 2,S 1] (by rfl)
  have h2 := stepR base 4 4 true (S 5) (S 1) 7 (S 2::S 2::X) [S 2,S 2,S 1] (by rfl)
  have h3 := stepR base 4 1 false (S 2) (S 2) 1 (S 1::S 2::S 2::X) [S 2,S 1] (by rfl)
  have h4 := stepL base 1 2 true (S 1) (S 5) 1 (S 2::S 2::X) [S 2,S 2,S 1] (by rfl)
  have h5 := stepR base 2 3 true (S 2) (S 6) 7 (S 5::S 2::S 2::X) [S 2,S 1] (by rfl)
  have h6 := stepR base 3 1 false (S 2) (S 3) 1 (S 6::S 5::S 2::S 2::X) [S 1] (by rfl)
  have h7 := stepL base 1 1 false (S 6) (S 2) 3 (S 5::S 2::S 2::X) [S 3,S 1] (by rfl)
  have h8 := stepL base 1 3 false (S 5) (S 2) 3 (S 2::S 2::X) [S 2,S 3,S 1] (by rfl)
  have h9 := stepL base 3 1 false (S 2) (S 5) 3 (S 2::X) [S 2,S 2,S 3,S 1] (by rfl)
  have h10 := stepL base 1 2 true (S 2) (S 6) 1 X [S 5,S 2,S 2,S 3,S 1] (by rfl)
  have h11 := stepR base 2 1 false (S 5) (S 2) 5 (S 6::X) [S 2,S 2,S 3,S 1] (by rfl)
  simp only [Szero,left_zero,right_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact join (join (join (join (join (join (join (join (join (join (join (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

/-- Return through the 7-marker, consuming one 3-symbol and preserving Y. -/
theorem bankReturn (k n : Nat) (X Y : List Sym) :
    run base (22*k+19*n+29)
      (boundary 1 false (U 6 (k+1) ++ S 7::S 3::X) (U 2 n ++ Y)) =
    some (boundary 3 true (S 6::S 2::(U 6 (k+n) ++ S 7::X)) Y) := by
  have h0 := sweepL base 1 (S 6) (S 2) 3 (k+1) (S 7::S 3::X) (U 2 n ++ Y) (by rfl)
  rw [merge 2 (k+1) n,show k+1+n=k+n+1 by omega] at h0
  have h1 := Raw14037SixBank.seed X (U 2 (k+n) ++ Y)
  have h2 := Raw14037SixBank.loopMany (k+n) (S 7::X) Y
  simp only [U,List.replicate_succ,List.cons_append] at h0
  have h := join (join h0 h1) h2
  rw [show (k+1)*3+26+19*(k+n)=22*k+19*n+29 by omega] at h
  exact h

def G (v : Nat) (X Y : List Sym) : Prim := boundary 3 true (S 6::S 2::(U 6 v ++ S 7::X)) Y

theorem one5 (v : Nat) (X Y : List Sym) :
    run base (22*v+91) (G v (S 3::X) (S 1::Y)) =
      some (G (v+2) X Y) := by
  have h0 := Raw14037SixBank.turn1 (U 6 v ++ S 7::S 3::X) Y
  have h1 := Raw14037SixBank.inner v 0 X Y
  simpa only [G,U,List.replicate_zero,List.nil_append,Nat.add_zero,show 9+(22*(v+0+2)+3*0+38)=22*v+91 by omega] using join h0 h1

theorem five11 (v : Nat) (X : List Sym) :
    run base (22*v+168) (G v (S 3::X) [S 5,S 1,S 1]) =
      some (G (v+3) X [S 4,S 2]) := by
  have h0 := five11Prefix (U 6 v ++ S 7::S 3::X)
  have h1 := bankReturn (v+2) 1 X [S 4,S 2]
  simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,show v+2+1=v+3 by omega] at h1
  have h := join h0 h1
  rw [show 76+(22*(v+2)+19*1+29)=22*v+168 by omega] at h
  exact h

theorem four2 (v : Nat) (X : List Sym) :
    run base (22*v+69) (G v (S 3::X) [S 4,S 2]) =
      some (G v X [S 5,S 2,S 2,S 1]) := by
  have h0 := four2Prefix (U 6 v ++ S 7::S 3::X)
  have h1 := bankReturn v 0 X [S 5,S 2,S 2,S 1]
  simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,Nat.add_zero] at h1
  have h := join h0 h1
  rw [show 40+(22*v+19*0+29)=22*v+69 by omega] at h
  exact h

theorem five221 (v : Nat) (X : List Sym) :
    run base (22*v+120) (G v (S 3::X) [S 5,S 2,S 2,S 1]) =
      some (G (v+3) X [S 3,S 1]) := by
  have h0 := five221Prefix (U 6 v ++ S 7::S 3::X)
  have h1 := bankReturn v 3 X [S 3,S 1]
  simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] at h1
  have h := join h0 h1
  rw [show 34+(22*v+19*3+29)=22*v+120 by omega] at h
  exact h

theorem t11511_affine (v w : Nat) (X : List Sym) :
    run base (110*v+979) (G v (U 3 (w+5) ++ X) [S 1,S 1,S 5,S 1,S 1]) =
      some (G (v+10) (U 3 w ++ X) [S 3,S 1]) := by
  let Z := U 3 w ++ X
  have h0 := one5 v (S 3::S 3::S 3::S 3::Z) [S 1,S 5,S 1,S 1]
  have h1 := one5 (v+2) (S 3::S 3::S 3::Z) [S 5,S 1,S 1]
  have h2 := five11 (v+4) (S 3::S 3::Z)
  have h3 := four2 (v+7) (S 3::Z)
  have h4 := five221 (v+7) Z
  rw [show v+2+2=v+4 by omega] at h1
  rw [show v+4+3=v+7 by omega] at h2
  rw [show v+7+3=v+10 by omega] at h4
  have h := join (join (join (join h0 h1) h2) h3) h4
  rw [show 22*v+91+(22*(v+2)+91)+(22*(v+4)+168)+(22*(v+7)+69)+(22*(v+7)+120)=110*v+979 by omega] at h
  simpa only [Z,U,List.replicate_succ,List.cons_append] using h
#print axioms bankReturn
#print axioms t11511_affine
end Raw14037ATailAffine
