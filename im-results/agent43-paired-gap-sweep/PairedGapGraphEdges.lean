import PairedGapDrift
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- All short continuations below are counted scans, uniformly over
    the untouched exterior right tail. The three-digit macros are
    the exact reverse graph edges, not heuristic rewriting. -/

theorem edge_C_X (v : Variant) (U : List Bool) :
    Scan v C U x C (x++U) :=
  ⟨2,fun _ => rfl⟩

theorem edge_C_00 (v : Variant) (U : List Bool) :
    Scan v C U [false,false] B (true::true::U) :=
  ⟨2,fun _ => rfl⟩

theorem edge_C_001 (v : Variant) (U : List Bool) :
    Scan v C U [false,false,true] B (true::false::true::U) :=
  Scan.cat v (edge_C_00 v U) (scan_B1_head1 v (true::U))

theorem edge_B_11 (v : Variant) (U : List Bool) :
    Scan v B (true::U) [true,true] B (true::false::false::U) :=
  Scan.cat v (scan_B1_head1 v U) (scan_B1_head1 v (false::U))

theorem edge_A_00 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord (a+2) gs (b+1)) [false,false]
      C (sepWord 3 (a::gs) b) := by
  have h := scan_A0 v (gapWord (a+2) gs (b+1))
  change Scan v A (gapWord (a+2) gs (b+1)) [false]
    B (gapWord 0 (a::gs) (b+1)) at h
  exact Scan.cat v h (gap_B0 v 0 (a::gs) b)

theorem edge_A_001 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord (a+2) gs (b+2)) [false,false,true]
      A (gapWord 5 (a::gs) b) :=
  Scan.cat v (edge_A_00 v a gs (b+1)) (gap_C1 v 3 (a::gs) b)

theorem edge_A_000 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord (a+2) gs (b+1)) [false,false,false]
      A (gapWord 3 (a::gs) b) :=
  Scan.cat v (edge_A_00 v a gs b) (scan_C0 v (sepWord 3 (a::gs) b))

theorem edge_A_11 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v A (gapWord a gs (b+1)) [true,true]
      A (gapWord (a+3) gs b) :=
  Scan.cat v (scan_A1 v (gapWord a gs (b+1))) (gap_C1 v (a+1) gs b)

theorem edge_B_00 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v B (gapWord a gs (b+1)) [false,false]
      A (gapWord (a+3) gs b) :=
  Scan.cat v (gap_B0 v a gs b) (scan_C0 v (sepWord (a+3) gs b))

theorem edge_B_001 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v B (gapWord a gs (b+1)) [false,false,true]
      C (sepWord (a+4) gs b) :=
  Scan.cat v (edge_B_00 v a gs b) (scan_A1 v (gapWord (a+3) gs b))

theorem edge_B_000 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v B (gapWord a gs (b+1)) [false,false,false]
      B (gapWord 0 ((a+1)::gs) b) :=
  Scan.cat v (edge_B_00 v a gs b) (scan_A0 v (gapWord (a+3) gs b))

theorem edge_C_11 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v C (sepWord a gs (b+1)) [true,true]
      C (sepWord (a+3) gs b) :=
  Scan.cat v (gap_C1 v a gs b) (scan_A1 v (gapWord (a+2) gs b))

theorem edge_C_000 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    Scan v C (sepWord (a+2) gs (b+1)) [false,false,false]
      C (sepWord 3 (a::gs) b) :=
  Scan.cat v (edge_C_00 v (sepWord (a+2) gs (b+1))) (gap_B0 v 0 (a::gs) b)

/-- A leading double which crosses the reverse D->F edge becomes
    exactly one leading zero defect, preserving every subsequent bit. -/
theorem edge_double_11 (v : Variant) (U : List Bool) :
    Scan v B (true::true::U) [true,true]
      B (true::false::false::true::U) :=
  edge_B_11 v (true::U)

def zeroWord (U : List Bool) : List Bool :=
  true::false::false::true::U

/-- Repair of the leading zero defect requires no information about
    the tail, even when it contains arbitrarily many separators. -/
theorem zero_B0 (v : Variant) (U : List Bool) :
    Scan v B (zeroWord U) [false] C (xs 2 ++ true::U) := by
  exact Scan.cell v (exit_B_xC v (exit_B_00 v (true::U)))

theorem zero_B_001 (v : Variant) (U : List Bool) :
    Scan v B (zeroWord U) [false,false,true]
      C (xs 3 ++ true::U) :=
  Scan.cat v (Scan.cat v (zero_B0 v U) (scan_C0 v (xs 2 ++ true::U)))
    (scan_A1 v (true::(xs 2 ++ true::U)))

theorem zero_B_000 (v : Variant) (U : List Bool) :
    Scan v B (zeroWord U) [false,false,false]
      B (true::true::(xs 2 ++ true::U)) :=
  Scan.cat v (Scan.cat v (zero_B0 v U) (scan_C0 v (xs 2 ++ true::U)))
    (scan_A0 v (true::(xs 2 ++ true::U)))

#print axioms edge_C_X
#print axioms edge_C_00
#print axioms edge_C_001
#print axioms edge_B_11
#print axioms edge_A_00
#print axioms edge_A_001
#print axioms edge_A_000
#print axioms edge_A_11
#print axioms edge_B_00
#print axioms edge_B_001
#print axioms edge_B_000
#print axioms edge_C_11
#print axioms edge_C_000
#print axioms edge_double_11
#print axioms zero_B0
#print axioms zero_B_001
#print axioms zero_B_000
end BB6.Agent43.PairedGapSweep
