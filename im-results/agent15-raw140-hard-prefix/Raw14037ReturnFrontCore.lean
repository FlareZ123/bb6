import Raw140OrbitCore
namespace Raw14037ReturnFrontCore
open BB6BlockFAR Raw140Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
attribute [local irreducible] run boundary

def A (p : Nat) (R : List Sym) : Prim := boundary 0 true (U 3 p ++ [S 2]) R

theorem marker (v : Nat) (Y : List Sym) :
    run base (3*v+15) (boundary 4 false (S 1::U 3 v) (S 1::Y)) =
    some (boundary 4 false [] (U 1 (v+1) ++ S 5::Y)) := by
  have h0 := stepL base 4 3 true (S 1) (S 7) 3 (U 3 v) (S 1::Y) (by rfl)
  have h1 := stepR base 3 4 false (S 1) (S 1) 1 (S 7::U 3 v) Y (by rfl)
  have h2 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 v) (S 1::Y) (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 (U 3 (v+1)) Y (by rfl)
  have h4 := sweepL base 4 (S 3) (S 1) 3 (v+1) [] (S 5::Y) (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,List.append_nil,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3 h4
  have h := join (join (join (join h0 h1) h2) h3) h4
  simpa only [show 3+1+1+7+(v+1)*3=3*v+15 by omega,U,List.replicate_succ,List.cons_append] using h

/-- Two initial ones suffice; the remainder is an arbitrary frame. -/
theorem seed (Y : List Sym) :
    run base 60 (boundary 4 false [] (S 1::S 1::Y)) = some (A 3 (S 0::Y)) := by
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
  have h13 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 3 ++ S 0::Y) (by rfl)
  have h14 := sweepR base 0 (S 4) (S 3) 3 3 [S 2] (S 0::Y) (by rfl)
  simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_nil,List.nil_append,Szero,left_zero,right_zero,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact join (join (join (join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14


theorem prepare (p : Nat) (Y : List Sym) :
    run base (12*p+50) (A p (S 0::S 1::Y)) =
    some (boundary 1 true (U 5 (p+4)) Y) := by
  have h0 := stepR base 0 3 true (S 0) (S 7) 3 (U 3 p ++ [S 2]) (S 1::Y) (by rfl)
  have h1 := stepR base 3 4 false (S 1) (S 1) 1 (S 7::(U 3 p ++ [S 2])) Y (by rfl)
  have h2 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 p ++ [S 2]) (S 1::Y) (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 (U 3 (p+1) ++ [S 2]) Y (by rfl)
  have h4 := sweepL base 4 (S 3) (S 1) 3 (p+1) [S 2] (S 5::Y) (by rfl)
  have h5 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 (p+1) ++ S 5::Y) (by rfl)
  have h6 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 (p+2) ++ S 5::Y) (by rfl)
  have h7 := sweepR base 2 (S 1) (S 6) 3 (p+2) [S 4] (S 5::Y) (by rfl)
  have h8 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (p+2) ++ [S 4]) Y (by rfl)
  have h9 := sweepL base 1 (S 6) (S 2) 3 (p+2) [S 4] (S 2::Y) (by rfl)
  have h10 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (p+3) ++ Y) (by rfl)
  have h11 := sweepR base 1 (S 2) (S 5) 3 (p+3) [S 5] Y (by rfl)
  simp only [A,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,rep_cons] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have h := join (join (join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  simpa only [A,U,Szero,List.replicate_succ,List.cons_append,List.append_assoc,show 3+1+1+7+(p+1)*3+3+1+(p+2)*3+5+(p+2)*3+5+(p+3)*3=12*p+50 by omega] using h

theorem exit1 (k : Nat) (Y : List Sym) :
    run base (6*k+4) (boundary 1 true (U 5 k) (S 1::Y)) = some (A k (S 0::Y)) := by
  have h0 := stepR base 1 3 false (S 1) (S 0) 1 (U 5 k) Y (by rfl)
  have h1 := sweepL base 3 (S 5) (S 4) 3 k [] (S 0::Y) (by rfl)
  have h2 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 k ++ S 0::Y) (by rfl)
  have h3 := sweepR base 0 (S 4) (S 3) 3 k [S 2] (S 0::Y) (by rfl)
  simp only [U,List.append_nil,Bool.false_eq_true,ite_false,ite_true,Szero,left_zero] at h0 h1 h2 h3
  have h := join (join (join h0 h1) h2) h3
  simpa only [A,U,Szero,show 1+k*3+3+k*3=6*k+4 by omega] using h

theorem exit5 (k : Nat) (Y : List Sym) :
    run base (6*k+7) (boundary 1 true (U 5 k) (S 5::Y)) = some (A (k+1) Y) := by
  have h0 := stepR base 1 3 false (S 5) (S 4) 1 (U 5 k) Y (by rfl)
  have h1 := sweepL base 3 (S 5) (S 4) 3 k [] (S 4::Y) (by rfl)
  have h2 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 (k+1) ++ Y) (by rfl)
  have h3 := sweepR base 0 (S 4) (S 3) 3 (k+1) [S 2] Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,List.append_nil,Bool.false_eq_true,ite_false,ite_true,Szero,left_zero,rep_cons] at h0 h1 h2 h3
  have h := join (join (join h0 h1) h2) h3
  simpa only [A,U,List.replicate_succ,List.cons_append,show 1+k*3+3+(k+1)*3=6*k+7 by omega] using h

theorem cycle (p : Nat) (Y : List Sym) :
    run base (18*p+78) (A p (S 0::S 1::S 1::Y)) =
    some (A (p+4) (S 0::Y)) := by
  have h := join (prepare p (S 1::Y)) (exit1 (p+4) Y)
  simpa only [show 12*p+50+(6*(p+4)+4)=18*p+78 by omega] using h

theorem finishEven (p : Nat) (Y : List Sym) :
    run base (18*p+81) (A p (S 0::S 1::S 5::Y)) = some (A (p+5) Y) := by
  have h := join (prepare p (S 5::Y)) (exit5 (p+4) Y)
  simpa only [show 12*p+50+(6*(p+4)+7)=18*p+81 by omega,show p+4+1=p+5 by omega] using h

theorem finishOdd (p : Nat) (Y : List Sym) :
    run base 12 (A p (S 0::S 5::Y)) =
      some (boundary 4 true (S 1::(U 3 (p+1) ++ [S 2])) Y) := by
  have h0 := stepR base 0 3 true (S 0) (S 7) 3 (U 3 p ++ [S 2]) (S 5::Y) (by rfl)
  have h1 := stepR base 3 4 false (S 5) (S 5) 1 (S 7::(U 3 p ++ [S 2])) Y (by rfl)
  have h2 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 p ++ [S 2]) (S 5::Y) (by rfl)
  have h3 := stepR base 4 4 true (S 5) (S 1) 7 (U 3 (p+1) ++ [S 2]) Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3
  have h := join (join (join h0 h1) h2) h3
  simpa only [A,U,List.replicate_succ,List.cons_append] using h

def cost (p n : Nat) := 18*p*n+36*n*n+42*n

theorem many (p n : Nat) (Y : List Sym) :
    run base (cost p n) (A p (S 0::(U 1 (2*n) ++ Y))) = some (A (p+4*n) (S 0::Y)) := by
  induction n generalizing p with
  | zero => simp [cost,U,run]
  | succ n ih =>
    have h0 := cycle p (U 1 (2*n) ++ Y)
    have h1 := ih (p+4)
    have h := join h0 h1
    have hc : 18*p+78+cost (p+4) n = cost p (n+1) := by
      simp only [cost,Nat.mul_add,Nat.add_mul]; omega
    rw [hc,show p+4+4*n=p+4*(n+1) by omega] at h
    simpa only [show 2*(n+1)=2*n+1+1 by omega,U,List.replicate_succ,List.cons_append] using h

/-- Convert an even positive three-bank, preserving the entire right tail. -/
theorem even (n : Nat) (Y : List Sym) :
    run base (36*n*n+174*n+216)
      (boundary 4 false (S 1::U 3 (2*n+2)) (S 1::Y)) = some (A (4*n+8) Y) := by
  have h0 := marker (2*n+2) Y
  have h1 := seed (U 1 (2*n+1) ++ S 5::Y)
  have h2 := many 3 n (S 1::S 5::Y)
  have h3 := finishEven (3+4*n) Y
  have h := join (join (join h0 (by simpa only [show 2*n+2+1=2*n+1+1+1 by omega,U,List.replicate_succ,List.cons_append] using h1))
      (by simpa only [U,List.replicate_succ,List.cons_append,rep_cons] using h2)) h3
  rw [show 3*(2*n+2)+15+60+cost 3 n+(18*(3+4*n)+81)=36*n*n+174*n+216 by simp only [cost,Nat.mul_add,Nat.add_mul]; omega,
    show 3+4*n+5=4*n+8 by omega] at h
  exact h

theorem odd (n : Nat) (Y : List Sym) :
    run base (36*n*n+102*n+90)
      (boundary 4 false (S 1::U 3 (2*n+1)) (S 1::Y)) =
      some (boundary 4 true (S 1::(U 3 (4*n+4) ++ [S 2])) Y) := by
  have h0 := marker (2*n+1) Y
  have h1 := seed (U 1 (2*n) ++ S 5::Y)
  have h2 := many 3 n (S 5::Y)
  have h3 := finishOdd (3+4*n) Y
  have h := join (join (join h0 (by simpa only [U,List.replicate_succ,List.cons_append] using h1)) h2) h3
  rw [show 3*(2*n+1)+15+60+cost 3 n+12=36*n*n+102*n+90 by simp only [cost,Nat.mul_add,Nat.add_mul]; omega,
    show 3+4*n+1=4*n+4 by omega] at h
  exact h
#print axioms marker
#print axioms seed
#print axioms prepare
#print axioms many
#print axioms even
#print axioms odd
end Raw14037ReturnFrontCore
