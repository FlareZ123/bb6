import Raw140DoubleCore
import Raw140VariantTransfer

namespace Raw140BMarkerBlankExit
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

-- All lemmas use only the common base table.
theorem blankStart (Y : List Sym) :
    run base 15 (boundary 4 false [] (S 1::Y)) =
      some (boundary 1 false [] (S 1::S 5::Y)) := by
  have h0 := stepL base 4 3 true (S 0) (S 6) 3 [] (S 1::Y) (by rfl)
  have h1 := stepR base 3 4 false (S 1) (S 1) 1 [S 6] Y (by rfl)
  have h2 := stepL base 4 4 true (S 6) (S 2) 1 [] (S 1::Y) (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 [S 2] Y (by rfl)
  have h4 := stepL base 4 1 false (S 2) (S 1) 3 [] (S 5::Y) (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h1 h2 h3 h4
  exact join (join (join (join h0 h1) h2) h3) h4

/-- Collect the leading ones bank into 5s, retaining the entire right suffix. -/
theorem collect (n : Nat) (Y : List Sym) :
    run base (9*n+14) (boundary 1 false [] (U 1 n ++ S 5::Y)) =
      some (boundary 1 true (U 5 (n+2)) Y) := by
  have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 n ++ S 5::Y) (by rfl)
  have h1 := sweepR base 2 (S 1) (S 6) 3 n [S 4] (S 5::Y) (by rfl)
  have h2 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 n ++ [S 4]) Y (by rfl)
  have h3 := sweepL base 1 (S 6) (S 2) 3 n [S 4] (S 2::Y) (by rfl)
  have h4 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (n+1) ++ Y) (by rfl)
  have h5 := sweepR base 1 (S 2) (S 5) 3 (n+1) [S 5] Y (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,rep_cons] at h0 h1 h2 h3 h4 h5 ⊢
  have h := join (join (join (join (join h0 h1) h2) h3) h4) h5
  simpa only [show 1+n*3+5+n*3+5+(n+1)*3=9*n+14 by omega] using h

/-- Two more ones extend the leading bank by four, with arbitrary right frame. -/
theorem pumpAfterCollect (n : Nat) (Y : List Sym) :
    run base (9*n+40) (boundary 1 true (U 5 (n+2)) (S 1::S 1::Y)) =
      some (boundary 1 false [] (U 1 (n+4) ++ S 5::Y)) := by
  have h0 := stepR base 1 3 false (S 1) (S 0) 1 (U 5 (n+2)) (S 1::Y) (by rfl)
  have h1 := sweepL base 3 (S 5) (S 4) 3 (n+2) [] (S 0::S 1::Y) (by rfl)
  have h2 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 (n+2) ++ S 0::S 1::Y) (by rfl)
  have h3 := sweepR base 0 (S 4) (S 3) 3 (n+2) [S 2] (S 0::S 1::Y) (by rfl)
  have h4 := stepR base 0 3 true (S 0) (S 7) 3 (U 3 (n+2) ++ [S 2]) (S 1::Y) (by rfl)
  have h5 := stepR base 3 4 false (S 1) (S 1) 1 (S 7::(U 3 (n+2) ++ [S 2])) Y (by rfl)
  have h6 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 (n+2) ++ [S 2]) (S 1::Y) (by rfl)
  have h7 := stepR base 4 4 false (S 1) (S 5) 7 (U 3 (n+3) ++ [S 2]) Y (by rfl)
  have h8 := sweepL base 4 (S 3) (S 1) 3 (n+3) [S 2] (S 5::Y) (by rfl)
  have h9 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 (n+3) ++ S 5::Y) (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,rep_cons] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  have h := join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  simpa only [show 1+(n+2)*3+3+(n+2)*3+3+1+1+7+(n+3)*3+3=9*n+40 by omega] using h

theorem pump (n : Nat) (Y : List Sym) :
    run base (18*n+54) (boundary 1 false [] (U 1 n ++ S 5::S 1::S 1::Y)) =
      some (boundary 1 false [] (U 1 (n+4) ++ S 5::Y)) := by
  have h := join (collect n (S 1::S 1::Y)) (pumpAfterCollect n Y)
  simpa only [show 9*n+14+(9*n+40)=18*n+54 by omega] using h

/-- With no ones remaining after the delimiter, exit to the AR bank. -/
theorem finishAfterCollect (n : Nat) (Y : List Sym) :
    run base (6*n+19) (boundary 1 true (U 5 (n+2)) (S 5::Y)) =
      some (boundary 0 true (U 3 (n+3) ++ [S 2]) Y) := by
  have h0 := stepR base 1 3 false (S 5) (S 4) 1 (U 5 (n+2)) Y (by rfl)
  have h1 := sweepL base 3 (S 5) (S 4) 3 (n+2) [] (S 4::Y) (by rfl)
  have h2 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 (n+3) ++ Y) (by rfl)
  have h3 := sweepR base 0 (S 4) (S 3) 3 (n+3) [S 2] Y (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true,U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,rep_cons] at h0 h1 h2 h3 ⊢
  have h := join (join (join h0 h1) h2) h3
  simpa only [show 1+(n+2)*3+3+(n+3)*3=6*n+19 by omega] using h

theorem finish (n : Nat) (Y : List Sym) :
    run base (15*n+33) (boundary 1 false [] (U 1 n ++ S 5::S 5::Y)) =
      some (boundary 0 true (U 3 (n+3) ++ [S 2]) Y) := by
  simpa only [show 9*n+14+(6*n+19)=15*n+33 by omega] using
    join (collect n (S 5::Y)) (finishAfterCollect n Y)

/-- Iterate the two-ones pump for any number of pairs, preserving the suffix. -/
theorem pumpIter (j n : Nat) (Y : List Sym) :
    Reach base (boundary 1 false [] (U 1 n ++ S 5::(U 1 (2*j) ++ Y)))
      (boundary 1 false [] (U 1 (n+4*j) ++ S 5::Y)) := by
  induction j generalizing n with
  | zero => simpa [U] using Reach.refl base (boundary 1 false [] (U 1 n ++ S 5::Y))
  | succ j ih =>
    have h := pump n (U 1 (2*j) ++ Y)
    have h' := ih (n+4)
    have h0 : Reach base (boundary 1 false [] (U 1 n ++ S 5::(U 1 (2*(j+1)) ++ Y)))
        (boundary 1 false [] (U 1 (n+4) ++ S 5::(U 1 (2*j) ++ Y))) := by
      refine ⟨18*n+54,?_⟩
      simpa only [show 2*(j+1)=2*j+1+1 by omega,U,List.replicate_succ,List.cons_append] using h
    simpa only [show n+4+4*j=n+4*(j+1) by omega] using Reach.trans h0 h'

/-- Arbitrary odd leading bank, with an arbitrary residual right word. -/
theorem oddBlank (j : Nat) (Y : List Sym) :
    Reach base (boundary 4 false [] (U 1 (2*j+1) ++ S 5::Y))
      (boundary 0 true (U 3 (4*j+4) ++ [S 2]) Y) := by
  have h0 : Reach base (boundary 4 false [] (U 1 (2*j+1) ++ S 5::Y))
      (boundary 1 false [] (U 1 1 ++ S 5::(U 1 (2*j) ++ S 5::Y))) := by
    refine ⟨15,?_⟩
    simpa only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using blankStart (U 1 (2*j) ++ S 5::Y)
  have h1 := pumpIter j 1 (S 5::Y)
  have h2 : Reach base (boundary 1 false [] (U 1 (1+4*j) ++ S 5::S 5::Y))
      (boundary 0 true (U 3 (4*j+4) ++ [S 2]) Y) := by
    refine ⟨15*(1+4*j)+33,?_⟩
    simpa only [show 1+4*j+3=4*j+4 by omega] using finish (1+4*j) Y
  exact Reach.trans h0 (Reach.trans h1 h2)

#print axioms blankStart
#print axioms collect
#print axioms pump
#print axioms finish
#print axioms oddBlank
end Raw140BMarkerBlankExit
