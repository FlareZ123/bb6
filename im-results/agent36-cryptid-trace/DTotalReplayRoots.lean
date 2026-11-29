import CompleteReplay
import CountedSource
import DRootTransfer

namespace BB6.Agent36

open CryptidBoundary

/-- The counted-source section has one explicit trailing blank cell.
    The authentic D-root seed I(n) omits that cell; observational equivalence
    is supplied by the source's proved zero-padding theorem. -/
theorem I_obs_sect (n : Nat) (hn : 2 ≤ n) :
    BB6.BoundaryPadding.ObsEq
      (BB6.BoundaryPortfolio.I n)
      (BB6.Agent32Route.sect n []) := by
  have hlen : 2 + (n - 2) = n := Nat.add_sub_of_le hn
  have hrep : List.replicate n true =
      List.replicate 2 true ++ List.replicate (n - 2) true := by
    calc
      List.replicate n true =
          List.replicate (2 + (n - 2)) true := by rw [hlen]
      _ = List.replicate 2 true ++ List.replicate (n - 2) true := by
        symm
        exact List.replicate_append_replicate
  simpa [BB6.BoundaryPortfolio.I, BB6.Agent32Route.sect,
    CryptidBoundary.init, CryptidBoundary.run, hrep, List.append_assoc] using
    (BB6.BoundaryPadding.source_init_pad 0 1
      (List.replicate (n - 2) true))

/-- The four authenticated blank-root prefixes, expressed in the exact
    section representation consumed by CountedSource. -/
theorem d0_prefix_obs :
    BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run 36 (sourceBlank (0 : Fin 6)))
      (BB6.Agent32Route.sect 9 []) := by
  rw [source_blank_A36]
  simpa [BB6.BoundaryPortfolio.I] using I_obs_sect 9 (by decide)

theorem d3_prefix_obs :
    BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run 15 (sourceBlank (1 : Fin 6)))
      (BB6.Agent32Route.sect 5 []) := by
  rw [source_blank_B15]
  simpa [BB6.BoundaryPortfolio.I] using I_obs_sect 5 (by decide)

theorem d2_prefix_obs :
    BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run 92 (sourceBlank (2 : Fin 6)))
      (BB6.Agent32Route.sect 15 []) := by
  rw [source_blank_C92]
  simpa [BB6.BoundaryPortfolio.I] using I_obs_sect 15 (by decide)

theorem d1_prefix_obs :
    BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run 403 (sourceBlank (5 : Fin 6)))
      (BB6.Agent32Route.sect 39 []) := by
  rw [source_blank_F403]
  simpa [BB6.BoundaryPortfolio.I] using I_obs_sect 39 (by decide)

/-- Generic exact clock transfer: a terminal counted replay from a section
    reached after t primitive transitions puts the original source in frozen
    state 6 at t + p.c + 1, and proves no earlier frozen state. -/
theorem counted_root_exact
    (c : CryptidBoundary.Cfg) (t n : Nat) (hn : 2 ≤ n)
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hprefix : BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run t c) (BB6.Agent32Route.sect n []))
    (hr : BB6.Agent32Counted.sourceReplay plan n [] =
      BB6.Agent32Counted.Result.halt d p) :
    (CryptidBoundary.run (t + p.c + 1) c).st = 6 ∧
      ∀ u : Nat, u < t + p.c + 1 →
        (CryptidBoundary.run u c).st ≠ 6 :=
  BB6.Agent32Counted.rootReplay_exact
    c t n [] hn plan d p hprefix hr

/-- Exact counted-terminal consequence for each authentic source start.
    The final +1 is the F/1 terminal query entering absorbing state 6. -/
theorem d0_counted_root_exact
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 9 [] =
      BB6.Agent32Counted.Result.halt d p) :
    (CryptidBoundary.run (36 + p.c + 1)
      (sourceBlank (0 : Fin 6))).st = 6 ∧
      ∀ u : Nat, u < 36 + p.c + 1 →
        (CryptidBoundary.run u (sourceBlank (0 : Fin 6))).st ≠ 6 := by
  simpa using counted_root_exact (sourceBlank (0 : Fin 6)) 36 9
    (by decide) plan d p d0_prefix_obs hr

theorem d3_counted_root_exact
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 5 [] =
      BB6.Agent32Counted.Result.halt d p) :
    (CryptidBoundary.run (15 + p.c + 1)
      (sourceBlank (1 : Fin 6))).st = 6 ∧
      ∀ u : Nat, u < 15 + p.c + 1 →
        (CryptidBoundary.run u (sourceBlank (1 : Fin 6))).st ≠ 6 := by
  simpa using counted_root_exact (sourceBlank (1 : Fin 6)) 15 5
    (by decide) plan d p d3_prefix_obs hr

theorem d2_counted_root_exact
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 15 [] =
      BB6.Agent32Counted.Result.halt d p) :
    (CryptidBoundary.run (92 + p.c + 1)
      (sourceBlank (2 : Fin 6))).st = 6 ∧
      ∀ u : Nat, u < 92 + p.c + 1 →
        (CryptidBoundary.run u (sourceBlank (2 : Fin 6))).st ≠ 6 := by
  simpa using counted_root_exact (sourceBlank (2 : Fin 6)) 92 15
    (by decide) plan d p d2_prefix_obs hr

theorem d1_counted_root_exact
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 39 [] =
      BB6.Agent32Counted.Result.halt d p) :
    (CryptidBoundary.run (403 + p.c + 1)
      (sourceBlank (5 : Fin 6))).st = 6 ∧
      ∀ u : Nat, u < 403 + p.c + 1 →
        (CryptidBoundary.run u (sourceBlank (5 : Fin 6))).st ≠ 6 := by
  simpa using counted_root_exact (sourceBlank (5 : Fin 6)) 403 39
    (by decide) plan d p d1_prefix_obs hr

/-- A counted terminal at I9 is an actual halting certificate for raw D0. -/
theorem D0_halts_if_counted_terminal
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 9 [] =
      BB6.Agent32Counted.Result.halt d p) :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D0 0 := by
  apply (BB6.BoundaryPortfolio.D0_root_halts).mpr
  exact blank_A_halts_iff_I9.mp
    ⟨36 + p.c + 1, (d0_counted_root_exact plan d p hr).1⟩

/-- A counted terminal at I5 is an actual halting certificate for raw D3. -/
theorem D3_halts_if_counted_terminal
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 5 [] =
      BB6.Agent32Counted.Result.halt d p) :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D3 0 := by
  apply (BB6.BoundaryPortfolio.D3_root_halts).mpr
  exact blank_B_halts_iff_I5.mp
    ⟨15 + p.c + 1, (d3_counted_root_exact plan d p hr).1⟩

/-- A counted terminal at I15 is an actual halting certificate for raw D2. -/
theorem D2_halts_if_counted_terminal
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 15 [] =
      BB6.Agent32Counted.Result.halt d p) :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D2 0 := by
  apply (BB6.BoundaryPortfolio.D2_root_halts).mpr
  exact blank_C_halts_iff_I15.mp
    ⟨92 + p.c + 1, (d2_counted_root_exact plan d p hr).1⟩

/-- A counted terminal at I39 is an actual halting certificate for raw D1. -/
theorem D1_halts_if_counted_terminal
    (plan : BB6.Agent32Counted.Plan) (d : Nat)
    (p : BB6.Agent32Counted.Poly)
    (hr : BB6.Agent32Counted.sourceReplay plan 39 [] =
      BB6.Agent32Counted.Result.halt d p) :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D1 0 := by
  apply (BB6.BoundaryPortfolio.D1_root_halts).mpr
  exact blank_F_halts_iff_I39.mp
    ⟨403 + p.c + 1, (d1_counted_root_exact plan d p hr).1⟩

/-- Exact all-time decision interface for the four authenticated raw roots.
    This is an iff: the original blank-root machine halts exactly when the
    total source-faithful accelerated replay has a finite terminal plan. -/
theorem D0_totalReplay_iff :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D0 0 ↔
      ∃ plan d p, BB6.Agent32Guard.totalReplay plan 9 [] =
        BB6.Agent32Counted.Result.halt d p := by
  calc
    BB6.Portfolio.haltsFrom BB6.Portfolio.D0 0
        ↔ SourceHalts (sourceBlank (0 : Fin 6)) := by
          exact BB6.BoundaryPortfolio.D0_root_halts.trans
            BB6.Agent36.blank_A_halts_iff_I9.symm
    _ ↔ ∃ plan d p, BB6.Agent32Guard.totalReplay plan 9 [] =
          BB6.Agent32Counted.Result.halt d p := by
          exact BB6.Agent32Guard.source_prefix_iff
            (sourceBlank (0 : Fin 6)) 36 9 [] (by decide) d0_prefix_obs

theorem D3_totalReplay_iff :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D3 0 ↔
      ∃ plan d p, BB6.Agent32Guard.totalReplay plan 5 [] =
        BB6.Agent32Counted.Result.halt d p := by
  calc
    BB6.Portfolio.haltsFrom BB6.Portfolio.D3 0
        ↔ SourceHalts (sourceBlank (1 : Fin 6)) := by
          exact BB6.BoundaryPortfolio.D3_root_halts.trans
            BB6.Agent36.blank_B_halts_iff_I5.symm
    _ ↔ ∃ plan d p, BB6.Agent32Guard.totalReplay plan 5 [] =
          BB6.Agent32Counted.Result.halt d p := by
          exact BB6.Agent32Guard.source_prefix_iff
            (sourceBlank (1 : Fin 6)) 15 5 [] (by decide) d3_prefix_obs

theorem D2_totalReplay_iff :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D2 0 ↔
      ∃ plan d p, BB6.Agent32Guard.totalReplay plan 15 [] =
        BB6.Agent32Counted.Result.halt d p := by
  calc
    BB6.Portfolio.haltsFrom BB6.Portfolio.D2 0
        ↔ SourceHalts (sourceBlank (2 : Fin 6)) := by
          exact BB6.BoundaryPortfolio.D2_root_halts.trans
            BB6.Agent36.blank_C_halts_iff_I15.symm
    _ ↔ ∃ plan d p, BB6.Agent32Guard.totalReplay plan 15 [] =
          BB6.Agent32Counted.Result.halt d p := by
          exact BB6.Agent32Guard.source_prefix_iff
            (sourceBlank (2 : Fin 6)) 92 15 [] (by decide) d2_prefix_obs

theorem D1_totalReplay_iff :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D1 0 ↔
      ∃ plan d p, BB6.Agent32Guard.totalReplay plan 39 [] =
        BB6.Agent32Counted.Result.halt d p := by
  calc
    BB6.Portfolio.haltsFrom BB6.Portfolio.D1 0
        ↔ SourceHalts (sourceBlank (5 : Fin 6)) := by
          exact BB6.BoundaryPortfolio.D1_root_halts.trans
            BB6.Agent36.blank_F_halts_iff_I39.symm
    _ ↔ ∃ plan d p, BB6.Agent32Guard.totalReplay plan 39 [] =
          BB6.Agent32Counted.Result.halt d p := by
          exact BB6.Agent32Guard.source_prefix_iff
            (sourceBlank (5 : Fin 6)) 403 39 [] (by decide) d1_prefix_obs

#print axioms D0_totalReplay_iff
#print axioms D3_totalReplay_iff
#print axioms D2_totalReplay_iff
#print axioms D1_totalReplay_iff
#print axioms I_obs_sect
#print axioms d0_prefix_obs
#print axioms d3_prefix_obs
#print axioms d2_prefix_obs
#print axioms d1_prefix_obs
#print axioms counted_root_exact
#print axioms d0_counted_root_exact
#print axioms d3_counted_root_exact
#print axioms d2_counted_root_exact
#print axioms d1_counted_root_exact
#print axioms D0_halts_if_counted_terminal
#print axioms D3_halts_if_counted_terminal
#print axioms D2_halts_if_counted_terminal
#print axioms D1_halts_if_counted_terminal

end BB6.Agent36
