import AlternatingPhase
import AlternatingRoot
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry

/-- All long-tail histories on the authentic root obey these explicit
mod-2, mod-3, mod-4, and mod-8 restrictions. The Equal-only phase-one
case is confined to a single residue modulo six. -/
theorem long_tail_root {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hr : ShiftRoot A c) (hb : 3≤b) :
    let l := anchorLow k c h r b
    (c=1 ∧ h=M k ∧ b%2=1 ∧ (l%8=0 ∨ (l%4=2 ∧ b%6=5))) ∨
    (c=1 ∧ h=M k+1 ∧ b%2=0 ∧ (l%8=0 ∨ (l%4=2 ∧ b%6=4))) ∨
    (c=2 ∧ h=M k ∧ b%2=0 ∧ l%4=0) := by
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
  have hmod := long_tail_mod8 ht hs hb
  let l := anchorLow k c h r b
  change A%8=l%8 at hmod
  change (c=1 ∧ h=M k ∧ b%2=1 ∧ (l%8=0 ∨ (l%4=2 ∧ b%6=5))) ∨
    (c=1 ∧ h=M k+1 ∧ b%2=0 ∧ (l%8=0 ∨ (l%4=2 ∧ b%6=4))) ∨
    (c=2 ∧ h=M k ∧ b%2=0 ∧ l%4=0)
  rcases he with ⟨hc,hh,hpar,hmod3⟩ | ⟨hc,hh,hpar,hmod3⟩ | ⟨hc,hh,hpar,hmod3⟩
  · left
    refine ⟨hc,hh,hpar,?_⟩
    have hshape := root_one_shape hr.2 hc (by omega)
    rcases hshape with hz | heq
    · left; omega
    · right
      have hA4 : A%4=2 := by omega
      have hr' : ShiftRoot A 1 := by rw [←hc]; exact hr
      have he := root_equal_only_mod12 hr' hlarge hA4
      omega
  · right; left
    refine ⟨hc,hh,hpar,?_⟩
    have hshape := root_one_shape hr.2 hc (by omega)
    rcases hshape with hz | heq
    · left; omega
    · right
      have hA4 : A%4=2 := by omega
      have hr' : ShiftRoot A 1 := by rw [←hc]; exact hr
      have he := root_equal_only_mod12 hr' hlarge hA4
      omega
  · right; right
    refine ⟨hc,hh,hpar,?_⟩
    have hh := hc4 hc
    omega

#print axioms long_tail_root
end BB6.Agent2F321AlternatingBudget
