import CountedSource
import DRootTransfer

namespace BB6.Agent36

#check BB6.Agent32Route.sect
#check BB6.Agent32Route.Halts
#check BB6.Agent32Counted.Plan
#check BB6.Agent32Counted.totalReplay
#check BB6.Agent32Counted.rootReplay_exact
#check BB6.Agent32Counted.blankReplay_exact
#check BB6.Agent32Counted.sourceReplay_sound
#check BB6.BoundaryPortfolio.I
#check BB6.Agent36.SourceHalts

#eval BB6.BoundaryPortfolio.I 5
#eval BB6.Agent32Route.sect 5 []
#eval BB6.BoundaryPortfolio.I 9
#eval BB6.Agent32Route.sect 9 []
#eval BB6.BoundaryPortfolio.I 15
#eval BB6.Agent32Route.sect 15 []
#eval BB6.BoundaryPortfolio.I 39
#eval BB6.Agent32Route.sect 39 []

theorem d_four_root_totalReplay_diagnostic : True := by
  trivial

#print axioms d_four_root_totalReplay_diagnostic

end BB6.Agent36
