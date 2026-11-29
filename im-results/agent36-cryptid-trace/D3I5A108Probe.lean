import RouteBridge

namespace BB6.Agent36D3I5A108Probe

open BB6.Agent32Route

def smallLift (n d : Nat) : Nat := n % 3^d + 3^d

/-
Model-screening inputs only: residues emitted by the independent GMP trace_i5.cpp
after the source-family model's eleventh and twelfth pure-unary re-entries.
They are not yet identified with the Lean source endpoints s11/s12.
-/
def s11ResidueModel : Nat :=
  1555974963760197542967706004840914753776264853052460

def s12ResidueModel : Nat :=
  3192351007713704591986562849318510782268998873691762

theorem s11_residue_mod : s11ResidueModel % 3^108 = s11ResidueModel := by decide
theorem s12_residue_mod : s12ResidueModel % 3^108 = s12ResidueModel := by decide
#print axioms s11_residue_mod
theorem s11_routeTest_true :
    routeTest (smallLift s11ResidueModel 108) [] graph = true := by decide
#print axioms s11_routeTest_true

#print axioms s12_residue_mod

#eval 3^108
#eval routeTest (smallLift s11ResidueModel 108) [] graph
#eval routeTest (smallLift s12ResidueModel 108) [] graph

end BB6.Agent36D3I5A108Probe
