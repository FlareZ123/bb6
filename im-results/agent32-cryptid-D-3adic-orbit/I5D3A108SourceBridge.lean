import I5D3Twelve
import D3I5A108Probe
import RouteMembership
import RootTransfer

set_option maxRecDepth 180000
set_option maxHeartbeats 0

namespace BB6.Agent32I5A108SourceBridge

open CryptidBoundary
open BB6.BoundaryPadding
open BB6.Agent35I5Continuation
open BB6.Agent35I5Eleven
open BB6.Agent35I5Twelve
open BB6.Agent19.Physical
open BB6.Agent36D3I5A108Probe
open BB6.Agent32Route

/-- The unary section used by the counted route DAG. -/
def I (n : Nat) : CryptidBoundary.Cfg :=
  CryptidBoundary.init (List.replicate (n - 2) true)

/-- Exact padding equivalence between the DRegular unary source section and
    the counted route-DAG section. This is the same trailing-blank bridge
    used by the four-root totalReplay interface. -/
theorem I_obs_sect (n : Nat) (hn : 2 ≤ n) :
    ObsEq (I n) (sect n []) := by
  have hlen : 2 + (n - 2) = n := Nat.add_sub_of_le hn
  have hrep : List.replicate n true =
      List.replicate 2 true ++ List.replicate (n - 2) true := by
    calc
      List.replicate n true =
          List.replicate (2 + (n - 2)) true := by rw [hlen]
      _ = List.replicate 2 true ++ List.replicate (n - 2) true := by
        symm
        exact List.replicate_append_replicate
  simpa [I, sect, CryptidBoundary.init, CryptidBoundary.run,
    hrep, List.append_assoc] using
    (source_init_pad 0 1 (List.replicate (n - 2) true))

/-- The eleventh source-certified endpoint is exactly the unary section I_n. -/
theorem s11_sourceSection_eq_I :
    DRegularSource.sourceSection s11 = I s11.a := by
  simp [s11, q5FourthOut, q5FourthA, DRegularSource.sourceSection, I]

theorem s11_sourceSection_obs_sect :
    ObsEq (DRegularSource.sourceSection s11) (sect s11.a []) := by
  rw [s11_sourceSection_eq_I]
  exact I_obs_sect s11.a (by
    simp [s11, q5FourthOut, q5FourthA]
    omega)

/-- The source-certified eleven-return prefix, now expressed in the exact
    route-DAG section representation. -/
theorem s11_root_obs :
    ObsEq (run sourceElapsedEleven (sourceUnary 5)) (sect s11.a []) :=
  cfgEq_trans root_source_eleven s11_sourceSection_obs_sect

/-- A generic version of the route-DAG root transport, so the seed may be
    the authentic I5 source section rather than the I9 constant. -/
theorem root_section_halts_from
    (c : CryptidBoundary.Cfg) (t n : Nat) (v : List Bool)
    (h : ObsEq (run t c) (sect n v))
    (hh : Halts (sect n v)) : Halts c := by
  obtain ⟨s, hs⟩ := hh
  refine ⟨t + s, ?_⟩
  rw [run_add]
  exact (source_congr s h).2.2.2.trans hs

/-- Exact source residue identity: the GMP screening value is the residue
    of the Lean-certified eleventh endpoint, not a guessed episode label. -/
theorem s11_source_residue_eq_model :
    s11.a % 3^108 = s11ResidueModel := by
  decide

/-- The model's positive 108-layer route certificate therefore applies to
    the actual source-certified I5 endpoint. -/
theorem s11_source_routeTest :
    routeTest (smallParameter s11.a 108) [] graph = true := by
  have hsmall :
      smallParameter s11.a 108 = smallLift s11ResidueModel 108 := by
    simp [smallParameter, smallLift, s11_source_residue_eq_model,
      s11_residue_mod]
  rw [hsmall]
  exact s11_routeTest_true

/-- The authentic eleventh I5 endpoint lies in a certified terminal cylinder. -/
theorem s11_section_halts : Halts (sect s11.a []) :=
  graph_mod_halts s11.a (by
    simp [s11, q5FourthOut, q5FourthA]
    omega) s11_source_routeTest

/-- The actual I5 unary source seed halts, by composing the source prefix,
    the route-DAG terminal certificate, and the trailing-blank equivalence. -/
theorem s11_sourceUnary_halts :
    ∃ t, (CryptidBoundary.run t (sourceUnary 5)).st = 6 :=
  root_section_halts_from (sourceUnary 5) sourceElapsedEleven s11.a []
    s11_root_obs s11_section_halts

/-- Full original parsed D3 blank-root halting theorem. -/
theorem parsed_D3_blank_halts :
    BB6.Portfolio.haltsFrom
      (BB6.Portfolio.parseRLE BB6.Portfolio.rleD3)
      (0 : BB6.Portfolio.State) :=
  parsed_D3_root_source_iff.mpr s11_sourceUnary_halts

#print axioms s11_source_residue_eq_model
#print axioms s11_source_routeTest
#print axioms s11_section_halts
#print axioms s11_sourceUnary_halts
#print axioms parsed_D3_blank_halts

end BB6.Agent32I5A108SourceBridge
