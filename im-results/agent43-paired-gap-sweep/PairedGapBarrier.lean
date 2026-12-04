import PairedGapDrift
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- All alternating runs can terminate at a two-zero barrier rather
    than at the blank end of the actual tape. -/
theorem alt_barrier_exit (v : Variant) (a : Nat) (W : List Bool) :
    RightExit v B (xs a ++ [false,false] ++ W) (4*a+3)
      C (xs (a+1)++W) := by
  induction a with
  | zero => exact exit_B_00 v W
  | succ a ih =>
    have h := exit_B_xC v ih
    rw [show 4*a+3+4=4*(a+1)+3 by omega] at h
    simpa only [xs,List.cons_append,List.append_assoc,List.nil_append] using h

/-- One separator above a two-zero barrier. Its entire opaque suffix
    is preserved, independently of its length and contents. -/
theorem split_barrier_exit (v : Variant) (a b : Nat) (W : List Bool) :
    RightExit v B (xs a ++ true::(xs (b+1) ++ [false,false] ++ W))
      (4*(a+b)+19) C (xs a ++ jOut ++ xs b ++ W) := by
  induction a with
  | zero =>
    cases b with
    | zero => exact exit_B_10100 v W
    | succ b =>
      have h := exit_B_jC v (alt_barrier_exit v b W)
      rw [show 4*b+3+20=4*(0+(b+1))+19 by omega] at h
      simpa only [j_eq,xs,List.cons_append,List.append_assoc,List.nil_append] using h
  | succ a ih =>
    have h := exit_B_xC v ih
    rw [show 4*(a+b)+19+4=4*(a+1+b)+19 by omega] at h
    simpa only [xs,List.cons_append,List.append_assoc,List.nil_append] using h

/-- Exact defect transport is valid with an arbitrary suffix below
    the first two-zero barrier, even with arbitrarily many separators. -/
theorem sep_barrier_right_exit (v : Variant) (gs : List Nat) (a b : Nat) (W : List Bool) :
    RightExit v B (sepWord a gs (b+1) ++ [false,false] ++ W) (4*a+sepCost gs b)
      C (sepWord (a+2) gs b ++ W) := by
  induction gs generalizing a with
  | nil =>
    have h := split_barrier_exit v a b W
    rw [show 4*(a+b)+19=4*a+sepCost [] b by simp [sepCost]; omega] at h
    have hi : xs a ++ true::(xs (b+1) ++ [false,false] ++ W) =
        sepWord a [] (b+1) ++ [false,false] ++ W := by
      simp only [sepWord,sepBody,List.append_assoc,List.cons_append]
    have ho : xs a ++ jOut ++ xs b ++ W = sepWord (a+2) [] b ++ W := by
      have e : xs a ++ jOut ++ xs b = sepWord (a+2) [] b := by
        rw [jOut_eq, ← List.append_assoc, xs_add]
        simp only [sepWord,sepBody,List.append_assoc,List.singleton_append]
      rw [e]
    rwa [hi,ho] at h
  | cons g gs ih =>
    induction a with
    | zero =>
      have h := exit_B_jC v (ih g)
      rw [show 4*g+sepCost gs b+20=4*0+sepCost (g::gs) b by simp [sepCost]; omega] at h
      have hi : j ++ sepWord g gs (b+1) = sepWord 0 (g::gs) (b+1) := by
        simp only [sepWord,sepBody,j_eq,xs,List.nil_append,List.cons_append]
      have ho : jOut ++ sepWord (g+2) gs b = sepWord (0+2) (g::gs) b := by
        simp only [sepWord,sepBody,jOut_eq,List.append_assoc,List.cons_append,List.nil_append,Nat.zero_add]
      simpa only [← List.append_assoc,hi,ho] using h
    | succ a iha =>
      have h := exit_B_xC v iha
      rw [show 4*a+sepCost (g::gs) b+4=4*(a+1)+sepCost (g::gs) b by omega] at h
      simpa only [sepWord,xs,List.cons_append,List.append_assoc,List.nil_append,
        show a+1+2=(a+2)+1 by omega] using h

theorem gap_B0_barrier (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) (W : List Bool) :
    Scan v B (gapWord a gs (b+1)++[false,false]++W) [false]
      C (sepWord (a+3) gs b++W) := by
  apply Scan.cell v (n := 4*(a+1)+sepCost gs b)
  exact sep_barrier_right_exit v gs (a+1) b W

theorem gap_C1_barrier (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) (W : List Bool) :
    Scan v C (sepWord a gs (b+1)++[false,false]++W) [true]
      A (gapWord (a+2) gs b++W) :=
  Scan.cell v (exit_C_from_BC v (sep_barrier_right_exit v gs a b W))

/-- The nonterminal B-X macro can absorb a four-zero barrier without
    entering the opaque suffix. This removes two zero defects as well
    as moving the terminal gap; no assumption on suffix is required. -/
theorem gap_X_B_barrier (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) (W : List Bool) :
    Scan v B (gapWord a gs (b+2)++[false,false,false,false]++W) x
      A (gapWord (a+5) gs b++W) := by
  have h1 := gap_B0_barrier v a gs (b+1) ([false,false]++W)
  have h2 := gap_C1_barrier v (a+3) gs b W
  rw [List.append_assoc] at h2
  have h := Scan.cat v h1 h2
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

#print axioms alt_barrier_exit
#print axioms split_barrier_exit
#print axioms sep_barrier_right_exit
#print axioms gap_B0_barrier
#print axioms gap_C1_barrier
#print axioms gap_X_B_barrier
end BB6.Agent43.PairedGapSweep
