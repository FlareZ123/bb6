import RouteBridge

namespace BB6.Agent36D3I5A108Probe

open BB6.Agent32Route

def smallLift (n d : Nat) : Nat := n % 3^d + 3^d

/-
Model-only screening inputs: residues emitted by the independent GMP
trace_i5.cpp at C++ packet-reentry episodes 11 through 16. Their identification
with any particular Lean I5D3 source endpoint is not established here.
-/
def episode11ResidueModel : Nat :=
  1731581360285683008292004733370428422910060779664523

def episode12ResidueModel : Nat :=
  1555974963760197542967706004840914753776264853052460

def episode13ResidueModel : Nat :=
  3192351007713704591986562849318510782268998873691762

def episode14ResidueModel : Nat :=
  1112861486162532579737433245188389113041250981403104

def episode15ResidueModel : Nat :=
  3077629130359879475345973188556661739693017488879720

def episode16ResidueModel : Nat :=
  1392849268069593723655703818619961200506951517676764

theorem episode11_residue_mod : episode11ResidueModel % 3^108 = episode11ResidueModel := by decide
theorem episode12_residue_mod : episode12ResidueModel % 3^108 = episode12ResidueModel := by decide
theorem episode13_residue_mod : episode13ResidueModel % 3^108 = episode13ResidueModel := by decide
theorem episode14_residue_mod : episode14ResidueModel % 3^108 = episode14ResidueModel := by decide
theorem episode15_residue_mod : episode15ResidueModel % 3^108 = episode15ResidueModel := by decide
theorem episode16_residue_mod : episode16ResidueModel % 3^108 = episode16ResidueModel := by decide

theorem episode11_routeTest_false :
    routeTest (smallLift episode11ResidueModel 108) [] graph = false := by decide
theorem episode12_routeTest_false :
    routeTest (smallLift episode12ResidueModel 108) [] graph = false := by decide
theorem episode13_routeTest_false :
    routeTest (smallLift episode13ResidueModel 108) [] graph = false := by decide
theorem episode14_routeTest_false :
    routeTest (smallLift episode14ResidueModel 108) [] graph = false := by decide
theorem episode15_routeTest_false :
    routeTest (smallLift episode15ResidueModel 108) [] graph = false := by decide
theorem episode16_routeTest_false :
    routeTest (smallLift episode16ResidueModel 108) [] graph = false := by decide

#print axioms episode11_residue_mod
#print axioms episode12_residue_mod
#print axioms episode13_residue_mod
#print axioms episode14_residue_mod
#print axioms episode15_residue_mod
#print axioms episode16_residue_mod
#print axioms episode11_routeTest_false
#print axioms episode12_routeTest_false
#print axioms episode13_routeTest_false
#print axioms episode14_routeTest_false
#print axioms episode15_routeTest_false
#print axioms episode16_routeTest_false

#eval 3^108
#eval routeTest (smallLift episode11ResidueModel 108) [] graph
#eval routeTest (smallLift episode12ResidueModel 108) [] graph
#eval routeTest (smallLift episode13ResidueModel 108) [] graph
#eval routeTest (smallLift episode14ResidueModel 108) [] graph
#eval routeTest (smallLift episode15ResidueModel 108) [] graph
#eval routeTest (smallLift episode16ResidueModel 108) [] graph

end BB6.Agent36D3I5A108Probe
