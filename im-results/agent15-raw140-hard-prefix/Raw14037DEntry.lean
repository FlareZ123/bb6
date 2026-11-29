import Raw140ExtraCore
namespace Raw14037DEntry
open BB6BlockFAR Raw140Orbit Raw140Extra
attribute [local irreducible] boundary run
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Common frontSweep before the single sibling-dependent CR3 block exit. -/
theorem frontSweep (k : Nat) (Y : List Sym) :
    run base (12*k+16) (boundary 3 false (U 5 k) (S 2::Y)) =
      some (boundary 2 true (U 6 (k+2) ++ [S 4]) Y) := by
  have h0 := sweepL base 3 (S 5) (S 4) 3 k [] (S 2::Y) (by rfl)
  have h1 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 k ++ S 2::Y) (by rfl)
  have h2 := sweepR base 0 (S 4) (S 3) 3 k [S 2] (S 2::Y) (by rfl)
  have h3 := stepR base 0 4 false (S 2) (S 1) 3 (U 3 k ++ [S 2]) Y (by rfl)
  have h4 := sweepL base 4 (S 3) (S 1) 3 k [S 2] (S 1::Y) (by rfl)
  have h5 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 k ++ S 1::Y) (by rfl)
  have h6 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 (k+2) ++ Y) (by rfl)
  have h7 := sweepR base 2 (S 1) (S 6) 3 (k+2) [S 4] Y (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  have h := join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7
  rw [show k*3+3+k*3+3+k*3+3+1+(k+2)*3=12*k+16 by omega] at h
  exact h

/-- A closed framed suffix following the variant-dependent CR3 exit. -/
theorem suffix (X Y : List Sym) :
    run base 28 (boundary 4 true (S 0::X) (S 2::S 2::Y)) =
      some (boundary 3 false X (S 4::S 4::S 2::Y)) := by
  have h0 := stepR base 4 1 false (S 2) (S 2) 1 (S 0::X) (S 2::Y) (by rfl)
  have h1 := stepL base 1 2 true (S 0) (S 4) 1 X (S 2::S 2::Y) (by rfl)
  have h2 := stepR base 2 3 true (S 2) (S 6) 7 (S 4::X) (S 2::Y) (by rfl)
  have h3 := stepR base 3 1 false (S 2) (S 3) 1 (S 6::S 4::X) Y (by rfl)
  have h4 := stepL base 1 1 false (S 6) (S 2) 3 (S 4::X) (S 3::Y) (by rfl)
  have h5 := stepL base 1 1 true (S 4) (S 5) 5 X (S 2::S 3::Y) (by rfl)
  have h6 := stepR base 1 1 true (S 2) (S 5) 3 (S 5::X) (S 3::Y) (by rfl)
  have h7 := stepR base 1 3 false (S 3) (S 2) 1 (S 5::S 5::X) Y (by rfl)
  have h8 := stepL base 3 3 false (S 5) (S 4) 3 (S 5::X) (S 2::Y) (by rfl)
  have h9 := stepL base 3 3 false (S 5) (S 4) 3 X (S 4::S 2::Y) (by rfl)
  exact join (join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8) h9

/-- D-phase entry for any completion with the indicated CR3 exit. -/
theorem normalize (M : Table) (ext : Extends M)
    (hCR3 : blockExit M 2 true (S 3) = some ⟨3,4,true,S 0⟩)
    (k : Nat) (Y : List Sym) :
    run M (12*k+47) (boundary 3 false (U 5 k) (S 2::S 3::S 2::S 2::Y)) =
      some (boundary 3 false (U 6 (k+2) ++ [S 4]) (S 4::S 4::S 2::Y)) := by
  have h0 := run_ext M ext _ _ _ (frontSweep k (S 3::S 2::S 2::Y))
  have h1 := stepR M 2 4 true (S 3) (S 0) 3 (U 6 (k+2) ++ [S 4]) (S 2::S 2::Y) hCR3
  have h2 := run_ext M ext _ _ _ (suffix (U 6 (k+2) ++ [S 4]) Y)
  have h := join (join h0 h1) h2
  simpa only [show 12*k+16+3+28=12*k+47 by omega] using h

/-- Raw37's two filled rows suffice; F1 remains undefined. -/
theorem normalize37 (k : Nat) (Y : List Sym) :
    run (fill (some ⟨false,true,5⟩) (some ⟨false,true,4⟩)) (12*k+47)
      (boundary 3 false (U 5 k) (S 2::S 3::S 2::S 2::Y)) =
      some (boundary 3 false (U 6 (k+2) ++ [S 4]) (S 4::S 4::S 2::Y)) :=
  normalize _ (fill_extends _ _) (by rfl) k Y
#print axioms frontSweep
#print axioms suffix
#print axioms normalize
#print axioms normalize37
end Raw14037DEntry
