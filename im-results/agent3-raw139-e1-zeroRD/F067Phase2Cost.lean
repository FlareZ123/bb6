import TowerCost

namespace BB6.Agent3F067Phase2Cost
open F067Cost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! Exact affine summary of the 11 counted subcalls and final A0 absorption
in one F067 middle-phase body cycle. No tower list is constructed by the
summary evaluator. The source body proof is supplied separately. -/

def overhead : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, ks => g ks + overhead n (tick ks)

private theorem d_tick (ks : List Nat) : d (tick ks) = d ks := d_shift 2 ks

theorem overhead_eleven (ks : List Nat) : overhead 11 ks = 11*g ks+55*d ks := by
  simp only [overhead, g_tick, d_tick]
  omega

theorem overhead_ten (ks : List Nat) : overhead 10 ks = 10*g ks+45*d ks := by
  simp only [overhead, g_tick, d_tick]
  omega

def cycleDigits (ks : List Nat) : List Nat := absorb 4 (shift 22 ks)

def cycleSummary (a : Summary) : Summary :=
  ⟨530+4*a.g+58*a.d, 161+a.g+a.h+13*a.d+14*a.e,
    56+16*a.d, 10+4*a.d+4*a.e⟩

def cycleWeight (m k : Nat) (a : Summary) : Nat :=
  13*a.g+78*a.d+160*m+28*k+1283154

theorem cycleDigits_ne_nil (ks : List Nat) : cycleDigits ks ≠ [] := by
  simp [cycleDigits, absorb]

theorem cycle_summary (ks : List Nat) :
    summarize (cycleDigits ks) = cycleSummary (summarize ks) := by
  simp only [cycleDigits, absorb, tick, shift_add]
  change (⟨28*5+390+4*g (shift 26 ks)+6*d (shift 26 ks),
      5*5+136+g (shift 26 ks)+h (shift 26 ks)+e (shift 26 ks),
      56+16*d (shift 26 ks),10+4*d (shift 26 ks)+4*e (shift 26 ks)⟩ : Summary) = cycleSummary (summarize ks)
  rw [show (26:Nat)=2*13 by decide, g_shift, h_shift, d_shift, e_shift]
  change (⟨28*5+390+4*(g ks+13*d ks)+6*d ks,
      5*5+136+(g ks+13*d ks)+(h ks+13*e ks)+e ks,
      56+16*d ks,10+4*d ks+4*e ks⟩ : Summary) =
    ⟨530+4*g ks+58*d ks,161+g ks+h ks+13*d ks+14*e ks,
      56+16*d ks,10+4*d ks+4*e ks⟩
  congr 1 <;> omega

theorem absorb_after_eleven (ks : List Nat) (hne : ks ≠ []) :
    absorbCost 4 (shift 22 ks) = 244+2*g ks+23*d ks := by
  have h := shift_ne_nil 22 hne
  have ha : absorbCost 4 (shift 22 ks) =
      56+g (shift 22 ks)+(14*4+132)+g (tick (shift 22 ks)) := by
    cases ht : shift 22 ks with
    | nil => contradiction
    | cons k rest => rfl
  rw [ha, g_tick, d_shift, show (22:Nat)=2*11 by decide, g_shift]
  omega

/-- Both ten-call prefixes cost 920 primitive steps before the tower overhead;
    the eleventh subcall costs 160m+28k+1281990. -/
theorem cycle_weight (m k : Nat) (ks : List Nat) (hne : ks ≠ []) :
    920 + overhead 11 ks + (160*m+28*k+1281990) + absorbCost 4 (shift 22 ks) =
      cycleWeight m k (summarize ks) := by
  rw [overhead_eleven, absorb_after_eleven ks hne]
  change 920 + (11*g ks+55*d ks) + (160*m+28*k+1281990) + (244+2*g ks+23*d ks) =
    13*g ks+78*d ks+160*m+28*k+1283154
  omega

/-- The middle phase can now be evaluated with four integers regardless of
    the number of accumulated separator layers. -/
def foldSummary : Nat → Nat → Nat → Summary → Nat × Summary
  | 0, _, _, a => (0,a)
  | n+1, m, k, a =>
    let r := foldSummary n m (k+1) (cycleSummary a)
    (cycleWeight (m+n) k a + r.1, r.2)

def foldDigits : Nat → List Nat → List Nat
  | 0, ks => ks
  | n+1, ks => foldDigits n (cycleDigits ks)

def foldWeight : Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _ => 0
  | n+1, m, k, ks =>
    cycleWeight (m+n) k (summarize ks)+foldWeight n m (k+1) (cycleDigits ks)

theorem fold_summary_exact (n m k : Nat) (ks : List Nat) :
    foldSummary n m k (summarize ks) =
      (foldWeight n m k ks, summarize (foldDigits n ks)) := by
  induction n generalizing k ks with
  | zero => rfl
  | succ n ih =>
    simp only [foldSummary, foldWeight, foldDigits, ← cycle_summary, ih]

theorem foldDigits_ne_nil (n : Nat) (ks : List Nat) (hne : ks ≠ []) : foldDigits n ks ≠ [] := by
  induction n generalizing ks with
  | zero => exact hne
  | succ n ih => exact ih (cycleDigits ks) (cycleDigits_ne_nil ks)

/-- Division-free telescoping identity for the tower portion of a cycle.
    Useful for independent exact arithmetic checks of a large phase. -/
theorem cycle_telescope (a : Summary) :
    9*(13*a.g+78*a.d)+39*a.g+104*(cycleSummary a).d+14846 =
      39*(cycleSummary a).g+104*a.d := by
  simp only [cycleSummary]
  omega

#print axioms cycle_summary
#print axioms cycle_weight
#print axioms fold_summary_exact
#print axioms cycle_telescope
end BB6.Agent3F067Phase2Cost
