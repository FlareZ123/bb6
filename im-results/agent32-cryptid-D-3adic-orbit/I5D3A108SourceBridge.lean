import I5D3Eleven
import RouteMembership

set_option maxRecDepth 180000
set_option maxHeartbeats 0

namespace BB6.Agent32I5SourceRouteTransport

open CryptidBoundary
open BB6.BoundaryPadding
open BB6.Agent35I5Continuation
open BB6.Agent35I5Eleven
open BB6.Agent32Route

/-- The unary section used by the counted route DAG. -/
def I (n : Nat) : CryptidBoundary.Cfg :=
  CryptidBoundary.init (List.replicate (n - 2) true)

/-- Exact padding equivalence between a unary source section and the
    corresponding counted route-DAG section. -/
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

/-- The source-certified eleventh I5 endpoint is the unary section I_n. -/
theorem s11_sourceSection_eq_I :
    DRegularSource.sourceSection s11 = I s11.a := by
  simp [s11, q5FourthOut, q5FourthA, DRegularSource.sourceSection, I]

theorem s11_sourceSection_obs_sect :
    ObsEq (DRegularSource.sourceSection s11) (sect s11.a []) := by
  rw [s11_sourceSection_eq_I]
  exact I_obs_sect s11.a (by
    simp [s11, q5FourthOut, q5FourthA]
    omega)

/-- The source-certified eleven-return prefix, expressed in the exact
    route-DAG section representation. This does not assert route membership. -/
theorem s11_root_obs :
    ObsEq (run sourceElapsedEleven (sourceUnary 5)) (sect s11.a []) :=
  cfgEq_trans root_source_eleven s11_sourceSection_obs_sect

/-- Generic source-prefix transport for any positive route-DAG certificate. -/
theorem root_section_halts_from
    (c : CryptidBoundary.Cfg) (t n : Nat) (v : List Bool)
    (h : ObsEq (run t c) (sect n v))
    (hh : Halts (sect n v)) : Halts c := by
  obtain ⟨s, hs⟩ := hh
  refine ⟨t + s, ?_⟩
  rw [run_add]
  exact (source_congr s h).2.2.2.trans hs

#print axioms I_obs_sect
#print axioms s11_sourceSection_eq_I
#print axioms s11_root_obs
#print axioms root_section_halts_from

end BB6.Agent32I5SourceRouteTransport
