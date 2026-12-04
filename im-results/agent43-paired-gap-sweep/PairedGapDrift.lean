import PairedGapOneCarry
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- A separator followed by alternating runs with at least two X's between
    successive separators. The last run has arbitrary length b. -/
def sepBody (gs : List Nat) (b : Nat) : List Bool :=
  match gs with
  | [] => true :: xs b
  | g::gs => true :: (xs (g+2) ++ sepBody gs b)

def sepWord (a : Nat) (gs : List Nat) (b : Nat) : List Bool :=
  xs a ++ sepBody gs b

def gapWord (a : Nat) (gs : List Nat) (b : Nat) : List Bool :=
  true :: sepWord a gs b

def sepCost (gs : List Nat) (b : Nat) : Nat :=
  match gs with
  | [] => 19 + 4*b
  | g::gs => 20 + 4*g + sepCost gs b

theorem sepWord_add (a k : Nat) (gs : List Nat) (b : Nat) :
    xs a ++ sepWord k gs b = sepWord (a+k) gs b := by
  simp only [sepWord, ← List.append_assoc, xs_add]

/-- Every intervening gap is invariant in a nonterminal right exit.
    Exact cost is linear in all gaps. The last gap loses one X. -/
theorem sep_right_exit (v : Variant) (gs : List Nat) (a b : Nat) :
    RightExit v B (sepWord a gs (b+1)) (4*a+sepCost gs b)
      C (sepWord (a+2) gs b) := by
  induction gs generalizing a with
  | nil =>
    have h := exit_B_split v a b
    change RightExit v B (sepWord a [] (b+1)) (4*(a+b)+19)
        C (xs a ++ jOut ++ xs b) at h
    rw [show 4*(a+b)+19=4*a+sepCost [] b by simp [sepCost]; omega] at h
    have ho : xs a ++ jOut ++ xs b = sepWord (a+2) [] b := by
      rw [jOut_eq, ← List.append_assoc, xs_add]
      simp only [sepWord, sepBody, List.append_assoc, List.singleton_append]
    rwa [ho] at h
  | cons g gs ih =>
    induction a with
    | zero =>
      have h := exit_B_jC v (ih g)
      rw [show 4*g+sepCost gs b+20=4*0+sepCost (g::gs) b by simp [sepCost]; omega] at h
      have hi : j ++ sepWord g gs (b+1) = sepWord 0 (g::gs) (b+1) := by
        simp only [sepWord, sepBody, j_eq, xs, List.nil_append, List.cons_append]
      have ho : jOut ++ sepWord (g+2) gs b = sepWord (0+2) (g::gs) b := by
        simp only [sepWord, sepBody, jOut_eq, List.append_assoc, List.cons_append,
          List.nil_append, Nat.zero_add]
      rwa [hi, ho] at h
    | succ a iha =>
      have h := exit_B_xC v iha
      rw [show 4*a+sepCost (g::gs) b+4=4*(a+1)+sepCost (g::gs) b by omega] at h
      simpa only [sepWord, xs, List.cons_append, List.append_assoc, List.nil_append,
        show a+1+2=(a+2)+1 by omega] using h

/-- B reading a zero above a separated word: one exact exit. -/
theorem gap_B0 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v B (gapWord a gs (b+1)) [false] C (sepWord (a+3) gs b) := by
  have h := sep_right_exit v gs (a+1) b
  exact Scan.cell v h

/-- C reading a one above a separated word: one exact exit. -/
theorem gap_C1 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v C (sepWord a gs (b+1)) [true] A (gapWord (a+2) gs b) :=
  Scan.cell v (exit_C_from_BC v (sep_right_exit v gs a b))

/-- The X wrapper on A is uniform, even with arbitrarily many separators. -/
theorem gap_X_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord a gs b) x B (gapWord (a+1) gs b) :=
  Scan.cat v (scan_A0 v (gapWord a gs b)) (scan_B1_head1 v (gapWord a gs b))

/-- The X wrapper on B preserves every internal gap, shifts five X's
    to the front, and removes two X's from the last run. -/
theorem gap_X_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v B (gapWord a gs (b+2)) x A (gapWord (a+5) gs b) := by
  have h := Scan.cat v (gap_B0 v a gs (b+1)) (gap_C1 v (a+3) gs b)
  exact h

/-- Two consecutive X wrappers on A: exact linear drift, all internal
    gaps unchanged. -/
theorem gap_XX_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord a gs (b+2)) (x ++ x) A (gapWord (a+6) gs b) :=
  Scan.cat v (gap_X_A v a gs (b+2)) (gap_X_B v (a+1) gs b)

/-- A crossing continuation from A inserts a fresh first separator;
    the previous first run becomes an unchanged internal gap. -/
theorem gap_J_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord (a+2) gs (b+2)) jCont A (gapWord 6 (a::gs) b) := by
  have h1 := scan_A0 v (gapWord (a+2) gs (b+2))
  change Scan v A (gapWord (a+2) gs (b+2)) [false]
    B (gapWord 0 (a::gs) (b+2)) at h1
  have h2 := gap_B0 v 0 (a::gs) (b+1)
  have h3 := gap_C1 v 3 (a::gs) b
  have h4 := scan_A1 v (gapWord 5 (a::gs) b)
  have h5 := scan_C0 v (false :: gapWord 5 (a::gs) b)
  exact Scan.cat v (Scan.cat v (Scan.cat v (Scan.cat v h1 h2) h3) h4) h5

/-- A crossing continuation from B inserts a leading double; the old
    first run increases by six X's. The last gap loses two X's. -/
theorem gap_J_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v B (gapWord a gs (b+2)) jCont B (gapWord 0 ((a+4)::gs) b) := by
  have h1 := gap_B0 v a gs (b+1)
  have h2 := scan_C0 v (sepWord (a+3) gs (b+1))
  have h3 := scan_A1 v (gapWord (a+3) gs (b+1))
  change Scan v A (gapWord (a+3) gs (b+1)) [true] C (sepWord (a+4) gs (b+1)) at h3
  have h4 := gap_C1 v (a+4) gs b
  have h5 := scan_A0 v (gapWord (a+6) gs b)
  change Scan v A (gapWord (a+6) gs b) [false] B (gapWord 0 ((a+4)::gs) b) at h5
  exact Scan.cat v (Scan.cat v (Scan.cat v (Scan.cat v h1 h2) h3) h4) h5

/-- Arbitrarily many double-X continuations before the terminal carry
    becomes short: no dependence on separator rank. -/
theorem gap_drift (v : Variant) (k a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord a gs (b+2*k)) (xs (2*k)) A
      (gapWord (a+6*k) gs b) := by
  induction k generalizing a with
  | zero =>
    exact ⟨0,fun _ => rfl⟩
  | succ k ih =>
    have h1 := gap_XX_A v a gs (b+2*k)
    have h2 := ih (a+6)
    have h := Scan.cat v h1 h2
    rw [show b+2*k+2=b+2*(k+1) by omega,
      show a+6+6*k=a+6*(k+1) by omega] at h
    have hh : x ++ x ++ xs (2*k) = xs (2*(k+1)) := by
      change xs (2*k+2)=xs (2*(k+1))
      rw [show 2*k+2=2*(k+1) by omega]
    rwa [hh] at h

#print axioms sep_right_exit
#print axioms gap_X_A
#print axioms gap_X_B
#print axioms gap_J_A
#print axioms gap_J_B
#print axioms gap_drift
end BB6.Agent43.PairedGapSweep
