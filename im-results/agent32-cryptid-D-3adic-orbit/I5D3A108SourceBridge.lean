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

/-- The exact finite suffix represented by a DRegular source endpoint. -/
def sourceSuffix (s : DRegular.L) : List Bool :=
  DRegularSource.oppairs s.q ++ List.replicate s.b true

/-- The DRegular source representation and the route-DAG section differ only
    by the certified trailing-blank padding. -/
theorem sourceSection_obs_sect (s : DRegular.L) (hn : 2 ≤ s.a) :
    ObsEq (DRegularSource.sourceSection s)
      (sect s.a (sourceSuffix s)) := by
  simpa [DRegularSource.sourceSection, sourceSuffix, sect,
    CryptidBoundary.init, CryptidBoundary.run, List.append_assoc] using
    (source_init_pad 0 1
      (List.replicate (s.a - 2) true ++
        DRegularSource.oppairs s.q ++ List.replicate s.b true))

/-- Generic transport from any authentic source prefix to a route-DAG section. -/
theorem root_section_halts_from
    (c : CryptidBoundary.Cfg) (t n : Nat) (v : List Bool)
    (h : ObsEq (run t c) (sect n v))
    (hh : Halts (sect n v)) : Halts c := by
  obtain ⟨s, hs⟩ := hh
  refine ⟨t + s, ?_⟩
  rw [run_add]
  exact (source_congr s h).2.2.2.trans hs

/-- If an authenticated DRegular endpoint enters the checked route DAG, the
    original I5 unary seed halts. This theorem deliberately leaves the
    finite route-membership premise explicit. -/
theorem source_root_halts_from_route
    (s : DRegular.L) (elapsed : Nat)
    (hRoot : ObsEq (run elapsed (sourceUnary 5))
      (DRegularSource.sourceSection s))
    (hn : 2 ≤ s.a)
    (hRoute : routeTest (smallParameter s.a 108) (sourceSuffix s) graph = true) :
    ∃ t, (run t (sourceUnary 5)).st = 6 := by
  have hObs : ObsEq (run elapsed (sourceUnary 5))
      (sect s.a (sourceSuffix s)) :=
    cfgEq_trans hRoot (sourceSection_obs_sect s hn)
  have hSection : Halts (sect s.a (sourceSuffix s)) := by
    apply small_test_sound graph graph_checked s.a (sourceSuffix s) hn
    have hl : graph.length = 107 := congrArg Prod.fst graph_size
    simpa [hl] using hRoute
  exact root_section_halts_from (sourceUnary 5) elapsed s.a
    (sourceSuffix s) hObs hSection

#print axioms sourceSection_obs_sect
#print axioms root_section_halts_from
#print axioms source_root_halts_from_route

end BB6.Agent32I5SourceRouteTransport
