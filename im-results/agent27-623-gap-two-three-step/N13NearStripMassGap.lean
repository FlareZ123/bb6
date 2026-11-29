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



/-! ## Complete n=13 strip exclusion

The far 13:1 branch has its own root-mass corridor.  It is disjoint from
the n=13 near corridor already excluded above, so together they rule out
every n=13 thin-strip root state.
-/

theorem n13_far_mass_bounds (m L : Nat)
    (hmLo : 531438 <= m) (hmHi : m <= 1594319)
    (hgap : absDiff L (13*m) <= 544) :
    7439588 <= L+m ∧ L+m <= 22321010 := by
  have hg := absDiff_le_both L (13*m) 544 hgap
  constructor <;> omega

/-- No genuine blank-root state in the n=13 far 13:1 predecessor strip. -/
theorem n13_far_ratio_root_excluded (n a d : Nat)
    (hseen : run n = some (HighLevelState.D a d))
    (hmLo : 531438 <= min a d) (hmHi : min a d <= 1594319)
    (hgap : absDiff (max a d) (13 * min a d) <= 544) :
    False := by
  have hmass := n13_far_mass_bounds (min a d) (max a d) hmLo hmHi hgap
  have hnotLo : ¬ n <= 54 := by
    intro hn
    have hm := run_mass_mono n 54 a d 2965430 3285134
      (by omega) hseen root_run_54
    omega
  have hnotHi : ¬ 61 <= n := by
    intro hn
    have hm := run_mass_mono 61 n 1349644 30982903 a d
      hn root_run_61 hseen
    omega
  have hcases : n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 := by omega
  rcases hcases with h55 | h56 | h57 | h58 | h59 | h60
  · subst n
    have hEq : some (HighLevelState.D 319702 8896323) =
        some (HighLevelState.D a d) := root_run_55.symm.trans hseen
    cases hEq
    have hmin : min 319702 8896323 = 319702 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 8576616 959138) =
        some (HighLevelState.D a d) := root_run_56.symm.trans hseen
    cases hEq
    have hmax : max 8576616 959138 = 8576616 := by decide
    have hmin : min 8576616 959138 = 959138 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both 8576616 (13 * 959138) 544 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 7617466 2877458) =
        some (HighLevelState.D a d) := root_run_57.symm.trans hseen
    cases hEq
    have hmin : min 7617466 2877458 = 2877458 := by decide
    rw [hmin] at hmHi
    omega
  · subst n
    have hEq : some (HighLevelState.D 4740000 8632418) =
        some (HighLevelState.D a d) := root_run_58.symm.trans hseen
    cases hEq
    have hmin : min 4740000 8632418 = 4740000 := by decide
    rw [hmin] at hmHi
    omega
  · subst n
    have hEq : some (HighLevelState.D 3892414 14220033) =
        some (HighLevelState.D a d) := root_run_59.symm.trans hseen
    cases hEq
    have hmin : min 3892414 14220033 = 3892414 := by decide
    rw [hmin] at hmHi
    omega
  · subst n
    have hEq : some (HighLevelState.D 10327618 11677272) =
        some (HighLevelState.D a d) := root_run_60.symm.trans hseen
    cases hEq
    have hmin : min 10327618 11677272 = 10327618 := by decide
    rw [hmin] at hmHi
    omega

/-- No genuine blank-root state in either n=13 terminal predecessor strip. -/
theorem no_n13_thin_strip_root (t u v : Nat)
    (hroot : run t = some (HighLevelState.D u v))
    (hlo : 3^12-3 <= min u v) (hhi : min u v+3 < 3^13)
    (hs : thinStrip u v 13) : False := by
  have h13lo : 3^12-3 = 531438 := by decide
  have h13hi : 3^13 = 1594323 := by decide
  rw [h13lo] at hlo
  rw [h13hi] at hhi
  have hmhi : min u v <= 1594319 := by omega
  unfold thinStrip at hs
  dsimp at hs
  rcases hs with hfar | hnear
  · have hgap : absDiff (max u v) (13*min u v) <= 544 := by
      unfold absDiff
      split <;> omega
    exact (n13_far_ratio_root_excluded t u v hroot hlo hmhi hgap).elim
  · have hgap : absDiff (4*max u v) (7*min u v) <= 350 := by
      unfold absDiff
      split <;> omega
    exact (n13_near_ratio_root_excluded t u v hroot hlo hmhi hgap).elim

/-- Since all n=13 root strips are empty, any target halt has scale n≥14;
the n=14 near branch is also removed, leaving n=14 far or n≥15. -/
theorem target_halt_implies_far_n14_or_deeper
    (hh : BusyBeaver.IsHalt target) :
    ∃ t u v n, run t = some (HighLevelState.D u v) ∧
      14 <= n ∧ 3^(n-1)-3 <= min u v ∧ min u v+3 < 3^n ∧
      ((n = 14 ∧ absDiff (max u v) (13*min u v) <= 579) ∨
       (15 <= n ∧ thinStrip u v n)) := by
  obtain ⟨t,u,v,n,hroot,hn,hlo,hhi,hcase⟩ :=
    target_halt_implies_far_n13_or_deeper hh
  rcases hcase with h13far | h14plus
  · have ⟨h13,hgap⟩ := h13far
    subst n
    have h13lo : 3^12-3 = 531438 := by decide
    have h13hi : 3^13 = 1594323 := by decide
    rw [h13lo] at hlo
    rw [h13hi] at hhi
    have hmhi : min u v <= 1594319 := by omega
    exact (n13_far_ratio_root_excluded t u v hroot hlo hmhi hgap).elim
  · obtain ⟨h14,hs⟩ := h14plus
    by_cases h15 : 15 <= n
    · exact ⟨t,u,v,n,hroot,by omega,hlo,hhi,Or.inr ⟨h15,hs⟩⟩
    · have hn14 : n = 14 := by omega
      subst n
      have hfar := no_n14_near_thin_strip_root t u v hroot hlo hhi hs
      have hgap : absDiff (max u v) (13*min u v) <= 579 := by
        unfold absDiff
        split <;> omega
      exact ⟨t,u,v,14,hroot,by omega,hlo,hhi,Or.inl ⟨rfl,hgap⟩⟩

/-! ## n=14 near-strip extension

The same mass-window argument eliminates the n=14 near 7:4 strip.  Only
four additional root checkpoints are needed; the existing n=11/n=12
module supplies steps 52--55 and step 51.
-/

theorem root_run_56 : run 56 = some (HighLevelState.D 8576616 959138) := by
  decide +kernel

theorem root_run_57 : run 57 = some (HighLevelState.D 7617466 2877458) := by
  decide +kernel

theorem root_run_58 : run 58 = some (HighLevelState.D 4740000 8632418) := by
  decide +kernel

theorem root_run_59 : run 59 = some (HighLevelState.D 3892414 14220033) := by
  decide +kernel

/-- The n=14 near 7:4 strip forces the total root mass into this interval. -/
theorem n14_near_mass_bounds (m L : Nat)
    (hmLo : 1594320 <= m) (hmHi : m <= 4782965)
    (hgap : absDiff (4*L) (7*m) <= 373) :
    4384287 <= L+m ∧ L+m <= 13153247 := by
  have hg := absDiff_le_both (4*L) (7*m) 373 hgap
  constructor <;> omega

/-- No genuine blank-root state in the n=14 near 7:4 predecessor strip. -/
theorem n14_near_ratio_root_excluded (n a d : Nat)
    (hseen : run n = some (HighLevelState.D a d))
    (hmLo : 1594320 <= min a d) (hmHi : min a d <= 4782965)
    (hgap : absDiff (4 * max a d) (7 * min a d) <= 373) :
    False := by
  have hmass := n14_near_mass_bounds (min a d) (max a d) hmLo hmHi
    (by simpa [Nat.mul_comm] using hgap)
  have hnotLo : ¬ n <= 51 := by
    intro hn
    have hm := run_mass_mono n 51 a d 1475146 1840152
      (by omega) hseen root_run_51
    omega
  have hnotHi : ¬ 59 <= n := by
    intro hn
    have hm := run_mass_mono 59 n 3892414 14220033 a d
      hn root_run_59 hseen
    omega
  have hcases : n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨
      n = 56 ∨ n = 57 ∨ n = 58 := by omega
  rcases hcases with h52 | h53 | h54 | h55 | h56 | h57 | h58
  · subst n
    have hEq : some (HighLevelState.D 365000 4425473) =
        some (HighLevelState.D a d) := root_run_52.symm.trans hseen
    cases hEq
    have hmin : min 365000 4425473 = 365000 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 4060470 1095032) =
        some (HighLevelState.D a d) := root_run_53.symm.trans hseen
    cases hEq
    have hmin : min 4060470 1095032 = 1095032 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 2965430 3285134) =
        some (HighLevelState.D a d) := root_run_54.symm.trans hseen
    cases hEq
    have hmax : max 2965430 3285134 = 3285134 := by decide
    have hmin : min 2965430 3285134 = 2965430 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 3285134) (7 * 2965430) 373 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 319702 8896323) =
        some (HighLevelState.D a d) := root_run_55.symm.trans hseen
    cases hEq
    have hmin : min 319702 8896323 = 319702 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 8576616 959138) =
        some (HighLevelState.D a d) := root_run_56.symm.trans hseen
    cases hEq
    have hmin : min 8576616 959138 = 959138 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 7617466 2877458) =
        some (HighLevelState.D a d) := root_run_57.symm.trans hseen
    cases hEq
    have hmax : max 7617466 2877458 = 7617466 := by decide
    have hmin : min 7617466 2877458 = 2877458 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 7617466) (7 * 2877458) 373 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 4740000 8632418) =
        some (HighLevelState.D a d) := root_run_58.symm.trans hseen
    cases hEq
    have hmax : max 4740000 8632418 = 8632418 := by decide
    have hmin : min 4740000 8632418 = 4740000 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 8632418) (7 * 4740000) 373 hgap
    omega

/-- A genuine root visit in the n=14 thin strip must use its far 13:1
branch; the near 7:4 branch is impossible. -/
theorem no_n14_near_thin_strip_root (t u v : Nat)
    (hroot : run t = some (HighLevelState.D u v))
    (hlo : 3^13-3 <= min u v) (hhi : min u v+3 < 3^14)
    (hs : thinStrip u v 14) :
    (max u v <= 13*min u v+579 ∧
      13*min u v <= max u v+579) := by
  have h14lo : 3^13-3 = 1594320 := by decide
  have h14hi : 3^14 = 4782969 := by decide
  rw [h14lo] at hlo
  rw [h14hi] at hhi
  have hmhi : min u v <= 4782965 := by omega
  unfold thinStrip at hs
  dsimp at hs
  rcases hs with hfar | hnear
  · exact hfar
  · have hgap : absDiff (4*max u v) (7*min u v) <= 373 := by
      unfold absDiff
      split <;> omega
    exact (n14_near_ratio_root_excluded t u v hroot hlo hmhi hgap).elim

/-- After excluding both near branches, a target halt must use a far strip
at n=13 or n=14, or have scale n≥15. -/
theorem target_halt_implies_far_n13_far_n14_or_deeper
    (hh : BusyBeaver.IsHalt target) :
    ∃ t u v n, run t = some (HighLevelState.D u v) ∧
      13 <= n ∧ 3^(n-1)-3 <= min u v ∧ min u v+3 < 3^n ∧
      ((n = 13 ∧ absDiff (max u v) (13*min u v) <= 544) ∨
       (n = 14 ∧ absDiff (max u v) (13*min u v) <= 579) ∨
       (15 <= n ∧ thinStrip u v n)) := by
  obtain ⟨t,u,v,n,hroot,hn,hlo,hhi,hcase⟩ :=
    target_halt_implies_far_n13_or_deeper hh
  by_cases h15 : 15 <= n
  · rcases hcase with h13far | ⟨h14,hs⟩
    · omega
    · exact ⟨t,u,v,n,hroot,hn,hlo,hhi,Or.inr (Or.inr ⟨h15,hs⟩)⟩
  · have hn13or14 : n = 13 ∨ n = 14 := by omega
    rcases hn13or14 with h13 | h14
    · subst n
      rcases hcase with hfar | h14plus
      · exact ⟨t,u,v,13,hroot,by omega,hlo,hhi,Or.inl hfar⟩
      · omega
    · subst n
      rcases hcase with h13far | h14plus
      · omega
      · obtain ⟨_,hs⟩ := h14plus
        have hfar := no_n14_near_thin_strip_root t u v hroot hlo hhi hs
        have hgap : absDiff (max u v) (13*min u v) <= 579 := by
          unfold absDiff
          split <;> omega
        exact ⟨t,u,v,14,hroot,by omega,hlo,hhi,Or.inr (Or.inl ⟨rfl,hgap⟩)⟩

#print axioms root_run_56
#print axioms root_run_57
#print axioms root_run_58
#print axioms root_run_59
#print axioms n14_near_mass_bounds
#print axioms n14_near_ratio_root_excluded
#print axioms no_n14_near_thin_strip_root
#print axioms target_halt_implies_far_n13_far_n14_or_deeper



/-! ## Complete n=14 strip exclusion -/

theorem n14_far_mass_bounds (m L : Nat)
    (hmLo : 1594320 <= m) (hmHi : m <= 4782965)
    (hgap : absDiff L (13*m) <= 579) :
    22319901 <= L+m ∧ L+m <= 66962089 := by
  have hg := absDiff_le_both L (13*m) 579 hgap
  constructor <;> omega

/-- No genuine blank-root state in the n=14 far 13:1 predecessor strip. -/
theorem n14_far_ratio_root_excluded (n a d : Nat)
    (hseen : run n = some (HighLevelState.D a d))
    (hmLo : 1594320 <= min a d) (hmHi : min a d <= 4782965)
    (hgap : absDiff (max a d) (13 * min a d) <= 579) :
    False := by
  have hmass := n14_far_mass_bounds (min a d) (max a d) hmLo hmHi hgap
  have hnotLo : ¬ n <= 60 := by
    intro hn
    have hm := run_mass_mono n 60 a d 10327618 11677272
      (by omega) hseen root_run_60
    omega
  have hnotHi : ¬ 66 <= n := by
    intro hn
    have hm := run_mass_mono 66 n 17308788 69010188 a d
      hn root_run_66 hseen
    omega
  have hcases : n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 := by omega
  rcases hcases with h61 | h62 | h63 | h64 | h65
  · subst n
    have hEq : some (HighLevelState.D 1349644 30982903) =
        some (HighLevelState.D a d) := root_run_61.symm.trans hseen
    cases hEq
    have hmin : min 1349644 30982903 = 1349644 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 29633260 4048956) =
        some (HighLevelState.D a d) := root_run_62.symm.trans hseen
    cases hEq
    have hmax : max 29633260 4048956 = 29633260 := by decide
    have hmin : min 29633260 4048956 = 4048956 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both 29633260 (13 * 4048956) 579 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 25584296 12146906) =
        some (HighLevelState.D a d) := root_run_63.symm.trans hseen
    cases hEq
    have hmin : min 25584296 12146906 = 12146906 := by decide
    rw [hmin] at hmHi
    omega
  · subst n
    have hEq : some (HighLevelState.D 13437378 36440768) =
        some (HighLevelState.D a d) := root_run_64.symm.trans hseen
    cases hEq
    have hmin : min 13437378 36440768 = 13437378 := by decide
    rw [hmin] at hmHi
    omega
  · subst n
    have hEq : some (HighLevelState.D 23003382 40312177) =
        some (HighLevelState.D a d) := root_run_65.symm.trans hseen
    cases hEq
    have hmin : min 23003382 40312177 = 23003382 := by decide
    rw [hmin] at hmHi
    omega

/-- No genuine blank-root state in either n=14 terminal predecessor strip. -/
theorem no_n14_thin_strip_root (t u v : Nat)
    (hroot : run t = some (HighLevelState.D u v))
    (hlo : 3^13-3 <= min u v) (hhi : min u v+3 < 3^14)
    (hs : thinStrip u v 14) : False := by
  have h14lo : 3^13-3 = 1594320 := by decide
  have h14hi : 3^14 = 4782969 := by decide
  rw [h14lo] at hlo
  rw [h14hi] at hhi
  have hmhi : min u v <= 4782965 := by omega
  unfold thinStrip at hs
  dsimp at hs
  rcases hs with hfar | hnear
  · have hgap : absDiff (max u v) (13*min u v) <= 579 := by
      unfold absDiff
      split <;> omega
    exact (n14_far_ratio_root_excluded t u v hroot hlo hmhi hgap).elim
  · have hgap : absDiff (4*max u v) (7*min u v) <= 373 := by
      unfold absDiff
      split <;> omega
    exact (n14_near_ratio_root_excluded t u v hroot hlo hmhi hgap).elim

/-- With all n=14 root strips excluded, a target halt has scale n≥15. -/
theorem target_halt_implies_n15_or_deeper
    (hh : BusyBeaver.IsHalt target) :
    ∃ t u v n, run t = some (HighLevelState.D u v) ∧
      15 <= n ∧ 3^(n-1)-3 <= min u v ∧ min u v+3 < 3^n ∧
      thinStrip u v n := by
  obtain ⟨t,u,v,n,hroot,hn,hlo,hhi,hcase⟩ :=
    target_halt_implies_far_n14_or_deeper hh
  rcases hcase with h14far | h15plus
  · have ⟨h14,hgap⟩ := h14far
    subst n
    have h14lo : 3^13-3 = 1594320 := by decide
    have h14hi : 3^14 = 4782969 := by decide
    rw [h14lo] at hlo
    rw [h14hi] at hhi
    have hmhi : min u v <= 4782965 := by omega
    exact (n14_far_ratio_root_excluded t u v hroot hlo hmhi hgap).elim
  · obtain ⟨h15,hs⟩ := h15plus
    exact ⟨t,u,v,n,hroot,by omega,hlo,hhi,hs⟩

/-! ## n=15 near-strip extension -/

theorem root_run_60 : run 60 = some (HighLevelState.D 10327618 11677272) := by
  decide +kernel

theorem root_run_61 : run 61 = some (HighLevelState.D 1349644 30982903) := by
  decide +kernel

theorem root_run_62 : run 62 = some (HighLevelState.D 29633260 4048956) := by
  decide +kernel

theorem root_run_63 : run 63 = some (HighLevelState.D 25584296 12146906) := by
  decide +kernel

theorem root_run_64 : run 64 = some (HighLevelState.D 13437378 36440768) := by
  decide +kernel

theorem root_run_65 : run 65 = some (HighLevelState.D 23003382 40312177) := by
  decide +kernel

theorem root_run_66 : run 66 = some (HighLevelState.D 17308788 69010188) := by
  decide +kernel

/-- The n=15 near 7:4 strip forces the total root mass into this interval. -/
theorem n15_near_mass_bounds (m L : Nat)
    (hmLo : 4782966 <= m) (hmHi : m <= 14348903)
    (hgap : absDiff (4*L) (7*m) <= 396) :
    13153058 <= L+m ∧ L+m <= 39459582 := by
  have hg := absDiff_le_both (4*L) (7*m) 396 hgap
  constructor <;> omega

/-- No genuine blank-root state in the n=15 near 7:4 predecessor strip. -/
theorem n15_near_ratio_root_excluded (n a d : Nat)
    (hseen : run n = some (HighLevelState.D a d))
    (hmLo : 4782966 <= min a d) (hmHi : min a d <= 14348903)
    (hgap : absDiff (4 * max a d) (7 * min a d) <= 396) :
    False := by
  have hmass := n15_near_mass_bounds (min a d) (max a d) hmLo hmHi
    (by simpa [Nat.mul_comm] using hgap)
  have hnotLo : ¬ n <= 57 := by
    intro hn
    have hm := run_mass_mono n 57 a d 7617466 2877458
      (by omega) hseen root_run_57
    omega
  have hnotHi : ¬ 64 <= n := by
    intro hn
    have hm := run_mass_mono 64 n 13437378 36440768 a d
      hn root_run_64 hseen
    omega
  have hcases : n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨
      n = 62 ∨ n = 63 := by omega
  rcases hcases with h58 | h59 | h60 | h61 | h62 | h63
  · subst n
    have hEq : some (HighLevelState.D 4740000 8632418) =
        some (HighLevelState.D a d) := root_run_58.symm.trans hseen
    cases hEq
    have hmin : min 4740000 8632418 = 4740000 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 3892414 14220033) =
        some (HighLevelState.D a d) := root_run_59.symm.trans hseen
    cases hEq
    have hmin : min 3892414 14220033 = 3892414 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 10327618 11677272) =
        some (HighLevelState.D a d) := root_run_60.symm.trans hseen
    cases hEq
    have hmax : max 10327618 11677272 = 11677272 := by decide
    have hmin : min 10327618 11677272 = 10327618 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 11677272) (7 * 10327618) 396 hgap
    omega
  · subst n
    have hEq : some (HighLevelState.D 1349644 30982903) =
        some (HighLevelState.D a d) := root_run_61.symm.trans hseen
    cases hEq
    have hmin : min 1349644 30982903 = 1349644 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 29633260 4048956) =
        some (HighLevelState.D a d) := root_run_62.symm.trans hseen
    cases hEq
    have hmin : min 29633260 4048956 = 4048956 := by decide
    rw [hmin] at hmLo
    omega
  · subst n
    have hEq : some (HighLevelState.D 25584296 12146906) =
        some (HighLevelState.D a d) := root_run_63.symm.trans hseen
    cases hEq
    have hmax : max 25584296 12146906 = 25584296 := by decide
    have hmin : min 25584296 12146906 = 12146906 := by decide
    rw [hmax, hmin] at hgap
    have hr := absDiff_le_both (4 * 25584296) (7 * 12146906) 396 hgap
    omega

/-- A genuine root visit in the n=15 thin strip must use its far 13:1
branch; the near 7:4 branch is impossible. -/
theorem no_n15_near_thin_strip_root (t u v : Nat)
    (hroot : run t = some (HighLevelState.D u v))
    (hlo : 3^14-3 <= min u v) (hhi : min u v+3 < 3^15)
    (hs : thinStrip u v 15) :
    (max u v <= 13*min u v+614 ∧
      13*min u v <= max u v+614) := by
  have h15lo : 3^14-3 = 4782966 := by decide
  have h15hi : 3^15 = 14348907 := by decide
  rw [h15lo] at hlo
  rw [h15hi] at hhi
  have hmhi : min u v <= 14348903 := by omega
  unfold thinStrip at hs
  dsimp at hs
  rcases hs with hfar | hnear
  · exact hfar
  · have hgap : absDiff (4*max u v) (7*min u v) <= 396 := by
      unfold absDiff
      split <;> omega
    exact (n15_near_ratio_root_excluded t u v hroot hlo hmhi hgap).elim

/-- After excluding the near branches through n=15, a target halt must use
a far strip at n=14 or 15, or have scale n≥16. -/
theorem target_halt_implies_far_n15_or_deeper
    (hh : BusyBeaver.IsHalt target) :
    ∃ t u v n, run t = some (HighLevelState.D u v) ∧
      15 <= n ∧ 3^(n-1)-3 <= min u v ∧ min u v+3 < 3^n ∧
      ((n = 15 ∧ absDiff (max u v) (13*min u v) <= 614) ∨
       (16 <= n ∧ thinStrip u v n)) := by
  obtain ⟨t,u,v,n,hroot,hn,hlo,hhi,hs⟩ :=
    target_halt_implies_n15_or_deeper hh
  by_cases h16 : 16 <= n
  · exact ⟨t,u,v,n,hroot,hn,hlo,hhi,Or.inr ⟨h16,hs⟩⟩
  · have h15 : n = 15 := by omega
    subst n
    have hfar := no_n15_near_thin_strip_root t u v hroot hlo hhi hs
    have hgap : absDiff (max u v) (13*min u v) <= 614 := by
      unfold absDiff
      split <;> omega
    exact ⟨t,u,v,15,hroot,by omega,hlo,hhi,Or.inl ⟨rfl,hgap⟩⟩

#print axioms root_run_65
#print axioms root_run_66
#print axioms n14_far_mass_bounds
#print axioms n14_far_ratio_root_excluded
#print axioms no_n14_thin_strip_root
#print axioms target_halt_implies_n15_or_deeper
#print axioms target_halt_implies_far_n15_or_deeper
#print axioms n13_far_mass_bounds
#print axioms n13_far_ratio_root_excluded
#print axioms no_n13_thin_strip_root
#print axioms target_halt_implies_far_n14_or_deeper
#print axioms target_halt_implies_far_n14_n15_or_deeper
#print axioms root_run_60
#print axioms root_run_61
#print axioms root_run_62
#print axioms root_run_63
#print axioms root_run_64
#print axioms n15_near_mass_bounds
#print axioms n15_near_ratio_root_excluded
#print axioms no_n15_near_thin_strip_root
#print axioms target_halt_implies_far_n14_n15_or_deeper

end BB6.Agent27N13NearMassGap
