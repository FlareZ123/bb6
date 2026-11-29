import R19LaR1d0LBP00058
import Raw19LaR1dAssembly
namespace BB6.Agent17Raw19LaR1d0LB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent17Raw19LaR1dAssembly

theorem exact_codes : branch 4 = R19LaR1d0LBP00058.codes := by decide

theorem bound : Bound 4 := by
  unfold Bound
  rw [exact_codes]
  exact R19LaR1d0LBP00058.safe

#print axioms bound
end BB6.Agent17Raw19LaR1d0LB
