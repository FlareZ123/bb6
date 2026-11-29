import Raw140OrbitCore
namespace Raw14037TwoBank
open BB6BlockFAR Raw140Orbit
attribute [local irreducible] boundary run
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem seed (Y : List Sym) :
    run base 21 (boundary 1 false [] (S 2::S 2::Y)) =
      some (boundary 3 false [S 5,S 5] (S 2::Y)) := by
  have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (S 2::S 2::Y) (by rfl)
  have h1 := stepR base 2 3 true (S 2) (S 6) 7 [S 4] (S 2::Y) (by rfl)
  have h2 := stepR base 3 1 false (S 2) (S 3) 1 [S 6,S 4] Y (by rfl)
  have h3 := stepL base 1 1 false (S 6) (S 2) 3 [S 4] (S 3::Y) (by rfl)
  have h4 := stepL base 1 1 true (S 4) (S 5) 5 [] (S 2::S 3::Y) (by rfl)
  have h5 := stepR base 1 1 true (S 2) (S 5) 3 [S 5] (S 3::Y) (by rfl)
  have h6 := stepR base 1 3 false (S 3) (S 2) 1 [S 5,S 5] Y (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4 h5 h6
  exact join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6

theorem oddFinal (k : Nat) (Y : List Sym) :
    run base (12*k+23) (boundary 3 false (U 5 k) (S 2::S 2::Y)) =
      some (boundary 3 true (U 6 (k+3) ++ [S 4]) Y) := by
  let R := S 2::S 2::Y
  have h0 := sweepL base 3 (S 5) (S 4) 3 k [] R (by rfl)
  have h1 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 k ++ R) (by rfl)
  have h2 := sweepR base 0 (S 4) (S 3) 3 k [S 2] R (by rfl)
  have h3 := stepR base 0 4 false (S 2) (S 1) 3 (U 3 k ++ [S 2]) (S 2::Y) (by rfl)
  have h4 := sweepL base 4 (S 3) (S 1) 3 k [S 2] (S 1::S 2::Y) (by rfl)
  have h5 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 k ++ S 1::S 2::Y) (by rfl)
  have h6 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 (k+2) ++ S 2::Y) (by rfl)
  have h7 := sweepR base 2 (S 1) (S 6) 3 (k+2) [S 4] (S 2::Y) (by rfl)
  have h8 := stepR base 2 3 true (S 2) (S 6) 7 (U 6 (k+2) ++ [S 4]) Y (by rfl)
  simp only [R,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have h := join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8
  rw [show k*3+3+k*3+3+k*3+3+1+(k+2)*3+7=12*k+23 by omega] at h
  simpa only [R,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil] using h

theorem cycle (k : Nat) (Y : List Sym) :
    run base (18*k+48) (boundary 3 false (U 5 k) (S 2::S 2::S 2::Y)) =
      some (boundary 3 false (U 5 (k+4)) (S 2::Y)) := by
  have h8 := oddFinal k (S 2::Y)
  have h9 := stepR base 3 1 false (S 2) (S 3) 1 (U 6 (k+3) ++ [S 4]) Y (by rfl)
  have h10 := sweepL base 1 (S 6) (S 2) 3 (k+3) [S 4] (S 3::Y) (by rfl)
  have h11 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (k+3) ++ S 3::Y) (by rfl)
  have h12 := sweepR base 1 (S 2) (S 5) 3 (k+3) [S 5] (S 3::Y) (by rfl)
  have h13 := stepR base 1 3 false (S 3) (S 2) 1 (U 5 (k+4)) Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero] at h8 h9 h10 h11 h12 h13
  have h := join (join (join (join (join h8 h9) h10) h11) h12) h13
  rw [show 12*k+23+1+(k+3)*3+5+(k+3)*3+1=18*k+48 by omega] at h
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil] using h

def cost (k n : Nat) : Nat := 18*k*n+36*n*n+12*n

theorem drain (k n : Nat) (Y : List Sym) :
    run base (cost k n) (boundary 3 false (U 5 k) (U 2 (2*n+1) ++ Y)) =
      some (boundary 3 false (U 5 (k+4*n)) (S 2::Y)) := by
  induction n generalizing k with
  | zero => simp [cost,U,run]
  | succ n ih =>
    have h0 := cycle k (U 2 (2*n) ++ Y)
    have h1 := ih (k+4)
    have h0' : run base (18*k+48) (boundary 3 false (U 5 k) (U 2 (2*(n+1)+1) ++ Y)) =
      some (boundary 3 false (U 5 (k+4)) (U 2 (2*n+1) ++ Y)) := by
      simpa only [show 2*(n+1)+1=2*n+1+1+1 by omega,U,List.replicate_succ,List.cons_append,List.append_assoc] using h0
    have h := join h0' h1
    have he : 18*k+48+cost (k+4) n = cost k (n+1) := by
      simp only [cost,Nat.mul_add,Nat.add_mul]; omega
    rw [he,show k+4+4*n=k+4*(n+1) by omega] at h
    exact h

theorem evenBank (n : Nat) (Y : List Sym) :
    run base (36*n*n+48*n+21) (boundary 1 false [] (U 2 (2*n+2) ++ Y)) =
      some (boundary 3 false (U 5 (4*n+2)) (S 2::Y)) := by
  have h0 := seed (U 2 (2*n) ++ Y)
  have h0' : run base 21 (boundary 1 false [] (U 2 (2*n+2) ++ Y)) =
      some (boundary 3 false (U 5 2) (U 2 (2*n+1) ++ Y)) := by
    simpa only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc] using h0
  have h := join h0' (drain 2 n Y)
  rw [show 21+cost 2 n=36*n*n+48*n+21 by unfold cost; omega,show 2+4*n=4*n+2 by omega] at h
  exact h
theorem oddBank (n : Nat) (Y : List Sym) :
    run base (36*n*n+24*n+8) (boundary 1 false [] (U 2 (2*n+1) ++ Y)) =
      some (boundary 3 true (U 6 (4*n+1) ++ [S 4]) Y) := by
  cases n with
  | zero =>
    have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (S 2::Y) (by rfl)
    have h1 := stepR base 2 3 true (S 2) (S 6) 7 [S 4] Y (by rfl)
    simp only [Szero,left_zero,ite_true] at h0 h1
    simpa [U] using join h0 h1
  | succ n =>
    have h0 := seed (U 2 (2*n+1) ++ Y)
    have h0' : run base 21 (boundary 1 false [] (U 2 (2*(n+1)+1) ++ Y)) =
        some (boundary 3 false (U 5 2) (U 2 (2*n+1) ++ S 2::Y)) := by
      simpa only [show 2*(n+1)+1=2*n+1+1+1 by omega,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,rep_cons] using h0
    have h := join (join h0' (drain 2 n (S 2::Y))) (oddFinal (2+4*n) Y)
    rw [show 21+cost 2 n+(12*(2+4*n)+23)=36*(n+1)*(n+1)+24*(n+1)+8 by
      simp only [cost,Nat.mul_add,Nat.add_mul]; omega,
      show 2+4*n+3=4*(n+1)+1 by omega] at h
    exact h
#print axioms seed
#print axioms oddFinal
#print axioms cycle
#print axioms drain
#print axioms evenBank
#print axioms oddBank
end Raw14037TwoBank
