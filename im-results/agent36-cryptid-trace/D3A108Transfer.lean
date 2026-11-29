import DTotalReplayRoots
import RouteMembershipFull

namespace BB6.Agent36D3A108Transfer

open CryptidBoundary BB6.BoundaryPadding BB6.Agent32Route BB6.BoundaryPortfolio

/-- Transfer a finite terminal route from any prepared section back through
    an arbitrary original-source prefix. This is the general-cursor version
    of RouteMembership.root_section_halts. -/
theorem root_section_halts_of (c : CryptidBoundary.Cfg)
    (t n : Nat) (v : List Bool)
    (h : BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run t c) (BB6.Agent32Route.sect n v))
    (hh : BB6.Agent32Route.Halts (BB6.Agent32Route.sect n v)) :
    BB6.Agent32Route.Halts c := by
  obtain ⟨s, hs⟩ := hh
  refine ⟨t+s, ?_⟩
  rw [CryptidBoundary.run_add]
  exact (BB6.BoundaryPadding.source_congr s h).2.2.2.symm.trans hs

/-- If the authentic D3/I5 source orbit reaches any empty-suffix unary seed
    in the certified A108 graph, then the raw D3 blank-root machine halts. -/
theorem D3_halts_of_A108_section (n t : Nat)
    (hprefix : BB6.BoundaryPadding.ObsEq
      (CryptidBoundary.run t (BB6.BoundaryPortfolio.I 5))
      (BB6.Agent32Route.sect n []))
    (hroute : BB6.Agent32Route.routeTest
      (BB6.Agent32Route.smallParameter n 108) [] BB6.Agent32Route.graph = true) :
    BB6.Portfolio.haltsFrom BB6.Portfolio.D3 0 := by
  have hsection : BB6.Agent32Route.Halts (BB6.Agent32Route.sect n []) :=
    BB6.Agent32Route.graph_mod_halts n [] hroute
  have hI5 : BB6.Agent32Route.Halts (BB6.BoundaryPortfolio.I 5) :=
    root_section_halts_of (BB6.BoundaryPortfolio.I 5) t n [] hprefix hsection
  exact (BB6.BoundaryPortfolio.D3_root_halts).mpr hI5

#print axioms root_section_halts_of
#print axioms D3_halts_of_A108_section

end BB6.Agent36D3A108Transfer
