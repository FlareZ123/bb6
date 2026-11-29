import Q0AdaptiveChain
import Q0PlusBarrier

namespace BB429Q0Macro.RankBarrier
open BB429Q0Macro

/-- The counterexample invalidates the original fixed short-window premise.
This replacement needs only one acceptable middle coefficient per scale
and uses a genuinely stronger crossing test. -/
theorem q0_adaptive_plus_chain_all {Reach : Nat → Nat → Prop} (src : Source Reach)
    {u n x y : Nat} (hu : 1000000≤u)
    (A : Nat → Nat) (hA : ∀ j, 21≤A j ∧ A j≤25)
    (hcert : ∀ a j, a∈adaptiveCoeffs A j → 5≤j → barrierPlus a j=true)
    (hn : n=23+32*u) (hx : x+24*u+19=13*2^n) (hy : y+13=2*x) :
    ¬ Reach x y := by
  obtain ⟨a,j,ha,hj,h1,h2⟩ := adaptive_chain_cover_all A hA u hu
  exact q0_plus_barrier src (by omega) (hcert a j ha hj) h1 h2 hn hx hy

#print axioms q0_adaptive_plus_chain_all
end BB429Q0Macro.RankBarrier
