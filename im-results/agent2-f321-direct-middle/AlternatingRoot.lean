import AlternatingResidue
import FrontierProducer
import MonotoneRoot
import Phase6
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleVirtual
open BB6.Agent2F321Phase6
open BB6.Agent31F321Density

/-- An authentic alternating feeder can be subjected to the same virtual
producer cuts as the direct-HM frontier, but the dyadic window is not
limited by the final High length. -/
theorem alternating_root_cut {k A c T e h r b p L n : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hr : ShiftRoot A c) (hp : n+4≤p) (hm : p≤M k) (hn : n+5≤M k)
    (hl : (denom r b*L+42*r*2^b)%2^p=congrLow k c h r b%2^p)
    (hcut : rejectFERecord n ⟨p,0,L,c,h⟩=true) :
    ∃ a d, Root a d ∧ A=4*(a+2) ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=2-c ∧
      accepts n (L/4) (2^(n+2)-7*(d+3)%2^(n+2)) := by
  obtain ⟨q,hq⟩ := anchor_residue ht hs hm hl
  obtain ⟨_,hfloor,_⟩ := anchor_low ht hs
  let s : Small := ⟨p,q,L,c,h⟩
  have hrep : Rep s A := hq
  have hc : c=1∨c=2 := hs.1
  have hA' : 4*2^(n+3)≤A := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) hn
    rw [show n+5=(n+3)+2 by omega,Nat.pow_add,show (2:Nat)^2=4 by decide] at hh
    exact Nat.le_trans (by simpa [Nat.mul_comm] using hh) hfloor
  have h8 : 8≤2^(n+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤n+3)
  have hlarge : 1<A-2 := by omega
  have hpow : 2^p*q=4*(2^(p-2)*q) := by
    have he : 2^p=2^(p-2)*4 := by
      calc
        2^p=2^((p-2)+2) := by congr 1 <;> omega
        _=_ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [he]
    ac_rfl
  rw [hpow] at hq
  have h4 : A%4=0 → L%4=0 := by omega
  have h2 : A%2=0 → L%2=0 := by omega
  change rejectFERecord n s=true at hcut
  simp only [rejectFERecord,Bool.and_eq_true] at hcut
  rcases small_output_producers hr.2 hlarge hc with he | hf | hmid
  · obtain ⟨a,ha,hout,hc'⟩ := he
    have hg : A=2*a+6 := by omega
    have hyes : s.phase=1 ∧ s.low%2=0 := ⟨hc',h2 (by omega)⟩
    have hs' := hcut.2
    rw [if_pos hyes] at hs'
    exact False.elim (rejectPoint_sound hs' (equal_window hrep hg ha (by simpa [s] using (show n+3≤p by omega)) (by omega)))
  · obtain ⟨a,ha,hout⟩ := hf
    have hg : A=4*(a+2) := by omega
    have hs' := hcut.1
    have hyes : s.low%4=0 := h4 (by omega)
    rw [if_pos hyes] at hs'
    exact False.elim (rejectPoint_sound hs' (farSmall_window hrep hc hg ha hp (by omega)))
  · obtain ⟨a,d,ha,hout,had,hd',hpar⟩ := hmid
    have hg : A=4*(a+2) := by omega
    exact ⟨a,d,ha,hg,had,hd',hpar,middle_virtual_window hrep hg ha hp (by omega) had⟩

/-- In a residue class incompatible with any Middle producer, the
virtual Far/Equal rejection is a complete root exclusion. -/
theorem alternating_root_excluded {k A c T e h r b p L n : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hp : n+4≤p) (hm : p≤M k) (hn : n+5≤M k)
    (hl : (denom r b*L+42*r*2^b)%2^p=congrLow k c h r b%2^p)
    (hcut : rejectFERecord n ⟨p,0,L,c,h⟩=true) (hL : L%4≠0) :
    ¬ ShiftRoot A c := by
  intro hr
  obtain ⟨a,d,ha,hA,_,_,_,_⟩ := alternating_root_cut ht hs hr hp hm hn hl hcut
  obtain ⟨q,hq⟩ := anchor_residue ht hs hm hl
  have hpow : 2^p*q=4*(2^(p-2)*q) := by
    have he : 2^p=2^(p-2)*4 := by
      calc
        2^p=2^((p-2)+2) := by congr 1 <;> omega
        _=_ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [he]
    ac_rfl
  rw [hpow] at hq
  omega

private theorem root_phase {a d : Nat} (hr : Root a d) :
    (a=1 ∧ d=1) ∨ Phase6 a d := by
  induction hr with
  | seed => exact Or.inl ⟨rfl,rfl⟩
  | step _ hm ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | hp
    · exact seed_step_phase6 hm
    · exact phase6_preserved hp hm

private theorem highs_root {h a d A D : Nat}
    (hh : Highs h a d A D) (hr : Root a d) : Root A D := by
  induction hh with
  | nil => exact hr
  | snoc ht ih =>
    apply Root.step ih
    simpa using (CounterMove.high _ _ (by omega : _ ≤ _))

private theorem fars_root {r a d A D : Nat}
    (hf : Fars r a d A D) (hr : Root a d) : Root A D := by
  induction hf with
  | nil => exact hr
  | snoc ht hd ih =>
    have hm : CounterMove _ _ _ _ := CounterMove.far _ _ (by omega) (by omega)
    have hsub : _ - 3*_ = _ := by omega
    rw [hsub] at hm
    exact Root.step ih hm

/-- Genuine phase-one Equal-only predecessors have an extra mod-3
restriction; it is independent of the virtual depth. -/
theorem root_equal_only_mod12 {A : Nat} (hr : ShiftRoot A 1)
    (ha : 8<A) (h4 : A%4=2) : A%12=10 := by
  obtain ⟨a,ha',he⟩ := root_one_two_mod4_equal hr.2 rfl (by omega)
  rcases root_phase ha' with ⟨h1,h2⟩ | hp
  · omega
  · unfold Phase6 at hp
    omega

#print axioms alternating_root_cut
#print axioms alternating_root_excluded
#print axioms root_equal_only_mod12
end BB6.Agent2F321AlternatingBudget
