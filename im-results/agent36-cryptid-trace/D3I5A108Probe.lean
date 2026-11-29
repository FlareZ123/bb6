import RouteBridge

namespace BB6.Agent36D3I5A108Probe

open BB6.Agent32Route

def smallLift (n d : Nat) : Nat := n % 3^d + 3^d

/-
Model-screening inputs only: residues emitted by the independent GMP trace_i5.cpp.
Episode 11 is the Lean I5D3Eleven.s11 endpoint; each subsequent episode advances
the source endpoint index by one. The arithmetic link to the Lean endpoint is
being separately source-verified.
-/
def s11ResidueModel : Nat :=
  1731581360285683008292004733370428422910060779664523

def s12ResidueModel : Nat :=
  1555974963760197542967706004840914753776264853052460

def s13ResidueModel : Nat :=
  3192351007713704591986562849318510782268998873691762

def s14ResidueModel : Nat :=
  1112861486162532579737433245188389113041250981403104

def s15ResidueModel : Nat :=
  3077629130359879475345973188556661739693017488879720

theorem s11_residue_mod : s11ResidueModel % 3^108 = s11ResidueModel := by decide
theorem s12_residue_mod : s12ResidueModel % 3^108 = s12ResidueModel := by decide
theorem s13_residue_mod : s13ResidueModel % 3^108 = s13ResidueModel := by decide
theorem s14_residue_mod : s14ResidueModel % 3^108 = s14ResidueModel := by decide
theorem s15_residue_mod : s15ResidueModel % 3^108 = s15ResidueModel := by decide

theorem s11_routeTest_true :
    routeTest (smallLift s11ResidueModel 108) [] graph = true := by decide
theorem s12_routeTest_false :
    routeTest (smallLift s12ResidueModel 108) [] graph = false := by decide
theorem s13_routeTest_false :
    routeTest (smallLift s13ResidueModel 108) [] graph = false := by decide
theorem s14_routeTest_false :
    routeTest (smallLift s14ResidueModel 108) [] graph = false := by decide
theorem s15_routeTest_false :
    routeTest (smallLift s15ResidueModel 108) [] graph = false := by decide

#print axioms s11_residue_mod
#print axioms s12_residue_mod
#print axioms s13_residue_mod
#print axioms s14_residue_mod
#print axioms s15_residue_mod
#print axioms s11_routeTest_true
#print axioms s12_routeTest_false
#print axioms s13_routeTest_false
#print axioms s14_routeTest_false
#print axioms s15_routeTest_false

#eval 3^108
#eval routeTest (smallLift s11ResidueModel 108) [] graph
#eval routeTest (smallLift s12ResidueModel 108) [] graph
#eval routeTest (smallLift s13ResidueModel 108) [] graph
#eval routeTest (smallLift s14ResidueModel 108) [] graph
#eval routeTest (smallLift s15ResidueModel 108) [] graph

end BB6.Agent36D3I5A108Probe
