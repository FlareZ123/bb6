import EqualHighMod384
import NoEqualDiagonal
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2F321EqualHighNoDiagonal

open BB6.Agent31F321Density
open BB6.Agent2F321Bulk
open BB6.Agent2F321EqualHigh
open BB6.Agent2F321EqualHighMod384
open BB6.Agent2F321NoEqualDiagonal

/-- The two exceptional modulo-768 residues 492 and 498 force a
    modulo-384 diagonal predecessor residue (5 and 2 respectively).
    The exact source/Phase12 backward obstruction rules both out. -/
theorem equalHigh_root_k_not_492_498
    {n k a A D : Nat}
    (hn : 0<n)
    (hr : CounterReach 1 1 n a a)
    (hh : HighRun k (2*a+4) 1 A D)
    (ht : A=D+1) :
    k%768≠492 ∧ k%768≠498 := by
  have hpred := equalHigh_root_predecessor_mod384
    (n:=n) (k:=k) (a:=a) (A:=A) (D:=D) hn hr hh ht
  constructor
  · intro hk
    have ha384 : a%384=5 := by
      simpa [equalHighTargetResidue,hk] using hpred
    exact no_root_diagonal_mod384_five hr hn ha384
  · intro hk
    have ha384 : a%384=2 := by
      simpa [equalHighTargetResidue,hk] using hpred
    exact no_root_diagonal_mod384_two hr hn ha384

/-- Combined source-certified residue classification: 22 of the original
    24 modulo-768 classes survive the exact diagonal-predecessor obstruction. -/
theorem equalHigh_root_k_mod768_refined
    {n k a A D : Nat}
    (hn : 0<n)
    (hr : CounterReach 1 1 n a a)
    (hh : HighRun k (2*a+4) 1 A D)
    (ht : A=D+1) :
    k%768 ∈ equalHighAllowedK768 ∧
      k%768≠492 ∧ k%768≠498 := by
  exact ⟨equalHigh_root_k_mod768 hn hr hh ht,
    equalHigh_root_k_not_492_498 hn hr hh ht⟩

#print axioms equalHigh_root_k_not_492_498
#print axioms equalHigh_root_k_mod768_refined

end BB6.Agent2F321EqualHighNoDiagonal
