import GeneralTailSource
import DualTailArithmetic
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

/-- Complementary quadratic window, on the same exact guarded source
relation as the forward near-power bound. -/
theorem source_dual_tail_quadratic {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (hj : k+1≤2^j) :
    b*b<2*r*(24*k+21)+(2*r+j+17)*b := by
  obtain ⟨C,hC,hbM,hrM,hm⟩ := source_tail_congruence ht hs hj
  exact dual_tail_quadratic hs.2.2.2.1 hs.2.2.1 hbM hrM hC hj hm

#print axioms source_dual_tail_quadratic
end BB6.Agent2F321AlternatingBudget
