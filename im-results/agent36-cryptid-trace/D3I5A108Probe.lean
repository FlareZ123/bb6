import RouteMembership

namespace BB6.Agent36D3I5A108Probe

open BB6.Agent32Route

/-
Model-screening inputs only: residues emitted by the independent GMP trace_i5.cpp
after the source-family model's eleventh and twelfth pure-unary re-entries.
They are not yet identified with the Lean source endpoints s11/s12.
-/
def s11ResidueModel : Nat :=
  1555974963760197542967706004840914753776264853052460

def s12ResidueModel : Nat :=
  3192351007713704591986562849318510782268998873691762

#eval 3^108
#eval routeTest (smallParameter s11ResidueModel 108) [] graph
#eval routeTest (smallParameter s12ResidueModel 108) [] graph

end BB6.Agent36D3I5A108Probe
