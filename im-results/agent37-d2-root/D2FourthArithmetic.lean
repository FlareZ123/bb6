import D2Arithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent37D2FourthArithmetic
open DRegular BB6.Agent37D2Arithmetic

def terminal4 : L := (DRegular.run 215 rejoin3).getD rejoin3
def m4 : Nat := (terminal4.a-16)/243
def rejoin4 : L := ⟨32768*m4+1849,3,2⟩

theorem run4 : DRegular.run 215 rejoin3 = some terminal4 := by decide
theorem terminal4_eq : terminal4 = ⟨243*m4+16,4,1⟩ := by decide
theorem terminal4_exit : next terminal4 = none := by decide
theorem rejoin4_canon : Canon rejoin4 := by unfold Canon; decide
#print axioms run4
#print axioms terminal4_eq
end BB6.Agent37D2FourthArithmetic
