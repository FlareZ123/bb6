import R19LaLaP01372
import Raw19LaLaAssembly
namespace BB6.Agent17Raw19LaLa0LD
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent17Raw19LaLaAssembly BB6.Agent17Raw19LaLa

theorem exact_codes : branch 12 = R19LaLaP01372.codes := by decide

theorem bound : Bound 12 := by
  unfold Bound
  rw [exact_codes]
  exact R19LaLaP01372.safe

theorem cover (rd : Bound 13) (ld1 : Bound 14) (rd1 : Bound 15) :
    ∀ m, compatible (BB6.Agent1Raw19_0La.child ⟨true,false,0⟩) m → WeightedBound 30000 m :=
  BB6.Agent17Raw19LaLaAssembly.cover bound rd ld1 rd1

#print axioms bound
#print axioms cover
end BB6.Agent17Raw19LaLa0LD
