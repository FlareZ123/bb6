import MonotoneRoot
import InfiniteFE
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321DirectMiddleVirtual

theorem danger_target {k T : Nat} (hd : Danger k T) : Target k T := by
  unfold Danger initialLow initialHigh scaleExp at hd
  unfold Target L M
  rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm] at hd
  exact hd

private theorem initial_mem (k e : Nat) : init k e∈compressed k e := by
  unfold compressed
  rw [show horizon k+5=(horizon k+4)+1 by omega]
  simp [smallFrontier]

/-- On the certified infinite parameter ray, all candidate root histories
    must use a genuinely alternating interior epoch entering the initial
    dangerous target itself, not just some direct-HM frontier leaf. -/
theorem multiple1024_root_alternating {t T : Nat} (ht : 1≤t)
    (hd : Danger (1024*t) T) (hr : ShiftRoot T 1) :
    ∃ a d A c, Root a d ∧ T=4*(a+2) ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=1 ∧
      ShiftRoot A c ∧ (c=1∨c=2) ∧ Alternation A c a d ∧
      accepts 8 ((init (1024*t) 1).low/4) (2^(8+2)-7*(d+3)%2^(8+2)) := by
  have hmem := initial_mem (1024*t) 1
  have hrep := (init_ready (e:=1) hd).1
  have hphase : Phase (init (1024*t) 1).phase := Or.inl rfl
  have hre := rejectFE_multiple1024 t 1 (Or.inl rfl)
  have hs := List.all_eq_true.mp hre _ hmem
  have hn : 8+4+2*(horizon (1024*t)+5)≤24*(1024*t)+21 := by
    have h := (horizon_properties (1024*t)).2
    omega
  obtain ⟨a,d,ha,hT,hlo,hhi,hp,hv⟩ :=
    record_middle_after_reject hd hmem hrep hn hphase hr hs
  have hp' : (d-a)%2=1 := by simpa [init] using hp
  have hbound := (frontier_window_bound hd hmem hrep hn).2
  have hlarge : 3≤d := by omega
  obtain ⟨A,c,hA,hc,hpath⟩ :=
    root_middle_requires_alternation (danger_target hd) (by omega) ha hT hlo hhi hp' hlarge
  exact ⟨a,d,A,c,ha,hT,hlo,hhi,hp',hA,hc,hpath,hv⟩

#print axioms multiple1024_root_alternating
end BB6.Agent2F321Monotone
