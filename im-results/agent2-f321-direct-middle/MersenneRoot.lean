import MersenneTail
import OneTailRoot
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry

/-- All authentic single-High-tail feeders lie in one congruence class
of only logarithmically many lengths, and use one leading label. -/
theorem one_tail_root_log {k A c T e h r j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 1)
    (hr : ShiftRoot A c) (hj : k+1≤2^j) :
    c=1 ∧ h=M k ∧ A%8=0 ∧ r%4=(k+2)%4 ∧ 2*r+1≤16+j := by
  obtain ⟨rfl,rfl,hA,hcong⟩ := one_tail_root ht hs hr
  exact ⟨rfl,rfl,hA,hcong,one_tail_log_exp ht hs hj⟩

#print axioms one_tail_root_log
end BB6.Agent2F321AlternatingBudget
