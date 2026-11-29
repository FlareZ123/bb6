import ThreeStepStripN13Source
import RootMassGapN11N12
import Lean.Elab.Tactic.Omega

/-!
# Root-specific exclusion of the n=13 near 7:4 predecessor strip

The n=13 near strip is eliminated by a short exact root-mass window.
The source-proved checkpoints at steps 47 and 52 bracket the entire
candidate mass interval, leaving only steps 48--51.  Those exact kernel
checkpoints either lie below the n=13 scale band or miss the 7:4 strip.

This is a finite-scale root-history theorem, not an all-depth invariant.
-/

namespace BB6.Agent27N13NearMassGap

open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49ParitySource
open BB6.Agent8RootCancellationBudgetBridge
open BB6.Agent48TerminalBudgetCounterexample
open BB6.Agent48RootMassGapN11N12
open BB6.Agent27ThreeStepStripSource
open BB6.Agent27ThreeStepN13Source

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The n=13 near 7:4 strip forces the total root mass into this narrow
interval.  The constants are exact integer roundings of
(11*m ± 350)/4 over 3^12-3 ≤ m ≤ 3^13-4. -/
theorem n13_near_mass_bounds (m L : Nat)
    (hmLo : 531438 <= m) (hmHi : m <= 1594319)
    (hgap : absDiff (4*L) (7*m) <= 350) :
    1461367 <= L+m ∧ L+m <= 4384464 := by
  have hg := absDiff_le_both (4*L) (7*m) 350 hgap
  constructor <;> omega

/-- No genuine blank-root state in the n=13 near 7:4 predecessor strip. -/
theorem n13_near_ratio_root_excluded (n a d : Nat)
    (hseen : run n = some (HighLevelState.D a d))
    (hmLo : 531438 <= min a d) (hmHi : min a d <= 1594319)
    (hgap : absDiff (4 * max a d) (7 * min a d) <= 350) :
    False := by
  have hmass := n13_near_mass_bounds (min a d) (max a d) hmLo hmHi
    (by simpa [Nat.mul_comm] using hgap)
  have hnotLo : ¬ n <= 47 := by
    intro hn
    have hm := run_mass_mono n 47 a d 145494 1278161
      (by omega) hseen root_run_47
    omega
  have hnotHi : ¬ 52 <= n := by
    intro hn
    have hm := run_mass_mono 52 n 365000 4425473 a d
      hn root_run_52 hseen
    omega
  have hcases : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 := by omega
  rcases hcases with h48 | h49 | h50 | h51
  · subst n
    have hEq : some (HighLevelState.D 1132670 436504) =
        some (HighLevelState.D a d) := root_run_48.symm.trans hseen
    cases hEq
    have hmin : min 1132670 436504 = 436504 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 696164 1309542) =
        some (HighLevelState.D a d) := root_run_49.symm.trans hseen
    cases hEq
    have hmax : max 696164 1309542 = 1309542 := by decide
    have hmin : min 696164 1309542 = 696164 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 1309542) (7 * 696164) 350 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 613374 2088523) =
        some (HighLevelState.D a d) := root_run_50.symm.trans hseen
    cases hEq
    have hmax : max 613374 2088523 = 2088523 := by decide
    have hmin : min 613374 2088523 = 613374 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 2088523) (7 * 613374) 350 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 1475146 1840152) =
        some (HighLevelState.D a d) := root_run_51.symm.trans hseen
    cases hEq
    have hmax : max 1475146 1840152 = 1840152 := by decide
    have hmin : min 1475146 1840152 = 1475146 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 1840152) (7 * 1475146) 350 hgap
    omega

/-- A genuine root visit in the n=13 thin strip must use its far 13:1
branch; the near 7:4 branch is impossible. -/
theorem no_n13_near_thin_strip_root (t u v : Nat)
    (hroot : run t = some (HighLevelState.D u v))
    (hlo : 3^12-3 <= min u v) (hhi : min u v+3 < 3^13)
    (hs : thinStrip u v 13) :
    (max u v <= 13*min u v+544 ∧
      13*min u v <= max u v+544) := by
  have h13lo : 3^12-3 = 531438 := by decide
  have h13hi : 3^13 = 1594323 := by decide
  rw [h13lo] at hlo
  rw [h13hi] at hhi
  have hmhi : min u v <= 1594319 := by omega
  unfold thinStrip at hs
  dsimp at hs
  rcases hs with hfar | hnear
  · exact hfar
  · have hgap : absDiff (4*max u v) (7*min u v) <= 350 := by
      unfold absDiff
      split <;> omega
    exact (n13_near_ratio_root_excluded t u v hroot hlo hmhi hgap).elim

/-- Any target halt now has either a far n=13 predecessor or a thin-strip
predecessor at depth at least 14.  The n=13 near branch is root-impossible. -/
theorem target_halt_implies_far_n13_or_deeper
    (hh : BusyBeaver.IsHalt target) :
    ∃ t u v n, run t = some (HighLevelState.D u v) ∧
      13 <= n ∧ 3^(n-1)-3 <= min u v ∧ min u v+3 < 3^n ∧
      ((n = 13 ∧ absDiff (max u v) (13*min u v) <= 544) ∨
       (14 <= n ∧ thinStrip u v n)) := by
  obtain ⟨t,u,v,n,hroot,hn,hlo,hhi,hs⟩ :=
    target_halt_implies_n13_thin_strip hh
  by_cases h14 : 14 <= n
  · exact ⟨t,u,v,n,hroot,hn,hlo,hhi,Or.inr ⟨h14,hs⟩⟩
  · have hn13 : n = 13 := by omega
    subst n
    have hfar := no_n13_near_thin_strip_root t u v hroot hlo hhi hs
    have hgap : absDiff (max u v) (13*min u v) <= 544 := by
      unfold absDiff
      split <;> omega
    exact ⟨t,u,v,13,hroot,by omega,hlo,hhi,Or.inl ⟨rfl,hgap⟩⟩

#print axioms n13_near_mass_bounds
#print axioms n13_near_ratio_root_excluded
#print axioms no_n13_near_thin_strip_root
#print axioms target_halt_implies_far_n13_or_deeper

end BB6.Agent27N13NearMassGap
