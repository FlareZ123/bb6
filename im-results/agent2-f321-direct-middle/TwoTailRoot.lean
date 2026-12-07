import TwoTailArithmetic
import AlternatingPhaseRoot
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry

/-- Two-High tails complete the short-tail modular classification:
phase one must use h=m+1 and k+r divisible by four; phase two uses
h=m and k+r even. -/
theorem two_tail_root {k A c T e h r : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 2)
    (hr : ShiftRoot A c) :
    (c=1 ∧ h=M k+1 ∧ A%8=0 ∧ (k+r)%4=0) ∨
    (c=2 ∧ h=M k ∧ A%4=0 ∧ (k+r)%2=0) := by
  obtain ⟨_,hfloor,_⟩ := anchor_low ht hs
  have hm : 4≤M k := by unfold M; omega
  have hp : 16≤2^M k := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hlarge : 8<A := by omega
  have hc := hs.1
  obtain ⟨hAe,hc4⟩ : A%2=0 ∧ (c=2 → A%4=0) := by
    rcases root_small_parity hr.2 hc with hseed | hpar
    · omega
    · have hA := hr.1
      constructor
      · omega
      · intro hc
        have hh := hpar.2 hc
        omega
  have he := even_anchor_phases ht hs hAe
  have hmod := two_tail_mod8 ht hs
  rcases he with ⟨hc,hh,hpar,hmod3⟩ | ⟨hc,hh,hpar,hmod3⟩ | ⟨hc,hh,hpar,hmod3⟩
  · omega
  · left
    have hshape := root_one_shape hr.2 hc (by omega)
    have hA8 : A%8=0 := by
      rcases hshape with hz | heq
      · exact hz
      · have hr' : ShiftRoot A 1 := by rw [←hc]; exact hr
        have he := root_equal_only_mod12 hr' hlarge (by omega)
        omega
    refine ⟨hc,hh,hA8,?_⟩
    unfold M at hh
    omega
  · right
    have hA4 := hc4 hc
    refine ⟨hc,hh,hA4,?_⟩
    unfold M at hh
    omega

#print axioms two_tail_root
end BB6.Agent2F321AlternatingBudget
